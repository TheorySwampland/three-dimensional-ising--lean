module

public import UniqueCFT.Entropy.Inner.Polygon.Increment
public import UniqueCFT.Entropy.Inner.Polygon.Section
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Entropy of a convex region elongated horizontally. Concavity is
an exact consequence of the intersection law for two sweeps. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Inner.Polygon

open MeasureTheory Set Filter Metric
open scoped Topology

open Real TwoSided
open UniqueCFT.Geometry.Polygon

/-- Mean entropy after extending the region to the right. -/
def elongated (S : Finset Site → ℝ) (A : Set ℂ) (t : ℝ) :=
  average S (extend A 0 t)

/-- The finite-arm increment gap of the horizontally elongated region. -/
def extensionGap (S : Finset Site → ℝ) (A : Set ℂ) (s t : ℝ) :=
  elongated S A s - elongated S A 0 - (elongated S A (t+s) - elongated S A t)

variable {S : Finset Site → ℝ} {M x s t : ℝ} {A B : Set ℂ}

theorem window_extend (ha : Window A) (ho : IsOpen A) (a b : ℝ) :
    Window (extend A a b) :=
  ⟨(extend_open ho a b).measurableSet, extend_bounded ha.bounded a b⟩

theorem average_extend (hs : TranslationInvariant S) (ha : Window A) (ho : IsOpen A)
    (a b : ℝ) : average S (extend A a b) = elongated S A (b-a) :=
  average_translate hs (window_extend ha ho _ _) (window_extend ha ho _ _)
    (-(a:ℂ)) (extend_translate A a b)

theorem elongated_zero (S : Finset Site → ℝ) (A : Set ℂ) :
    elongated S A 0 = average S A := by rw [elongated, extend_zero]

theorem elongated_concave (h : StripEntropy S M) (ha : Window A) (ho : IsOpen A)
    (hc : Convex ℝ A) : ConcaveOn ℝ (Ici 0) (elongated S A) := by
  apply concaveOn_of_decreasing_increment (fun _ _ => average_nonneg h.nonneg _)
  intro x s t hx hs ht
  have hh := average_submodular h.submod (window_extend ha ho (-s) x) (window_extend ha ho 0 (x+t))
  rw [extend_inter hc (neg_nonpos.mpr hs) hx (le_add_of_nonneg_right ht),
    extend_union (neg_nonpos.mpr hs) hx (le_add_of_nonneg_right ht),
    average_extend h.translate ha ho (-s) _, average_extend h.translate ha ho (-s) _,
    sub_neg_eq_add, sub_neg_eq_add, add_right_comm x t s] at hh
  exact hh

theorem extensionGap_lower (h : StripEntropy S M) (ha : Window A) (ho : IsOpen A)
    (hc : Convex ℝ A) (hs : 0 ≤ s) (ht : 0 ≤ t) (hb : Window B)
    (he : B ⊆ extend A 0 s \ A) :
    (∫ z in B, rootCost S (extend A 0 s) z - rootCost S (extend A (-t) 0) z) ≤
      extensionGap S A s t := by
  have hm : extend A 0 s ∩ extend A (-t) 0 = A := by
    rw [inter_comm, extend_inter hc (neg_nonpos.mpr ht) le_rfl hs, extend_zero]
  have hh := average_gap h ha (window_extend ha ho _ _) (window_extend ha ho _ _) hb hm he
  rw [union_comm, extend_union (neg_nonpos.mpr ht) le_rfl hs,
    average_extend h.translate ha ho (-t) s, average_extend h.translate ha ho (-t) 0,
    sub_neg_eq_add, sub_neg_eq_add, zero_add, add_comm s t] at hh
  rw [extensionGap, elongated_zero]
  exact hh

theorem rootCost_translate (S : Finset Site → ℝ) (A : Set ℂ) (z : ℂ) (a b u : ℝ) :
    rootCost S (extend A a b) ((u:ℂ)+z) = rootCost S (extend A (a-u) (b-u)) z := by
  unfold rootCost
  apply integral_congr_ae
  filter_upwards with d
  apply congrArg (lower S)
  ext i
  change (u:ℂ)+z + rotation d (embed i) ∈ extend A a b ↔
    z + rotation d (embed i) ∈ extend A (a-u) (b-u)
  constructor
  · rintro ⟨v,hv,hz⟩
    refine ⟨v-u, ⟨by linarith [hv.1],by linarith [hv.2]⟩, ?_⟩
    rw [Complex.ofReal_sub, show z + rotation d (embed i) - (v-u) =
      (u:ℂ)+z + rotation d (embed i) - v by ring]
    exact hz
  · rintro ⟨v,hv,hz⟩
    refine ⟨v+u, ⟨by linarith [hv.1],by linarith [hv.2]⟩, ?_⟩
    rw [Complex.ofReal_add, show (u:ℂ)+z + rotation d (embed i) - (v+u) =
      z + rotation d (embed i) - v by ring]
    exact hz

end UniqueCFT.Entropy.Sweep.Inner.Polygon
end
