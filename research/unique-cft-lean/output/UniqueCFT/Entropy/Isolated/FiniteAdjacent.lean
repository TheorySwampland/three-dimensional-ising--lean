module

public import UniqueCFT.Entropy.Isolated.Buffered
public import UniqueCFT.Entropy.Isolated.FiniteBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Removing the collars with a finite-length reading. Both the
reading and the radius can move in the approximation. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Isolated

open Geometry.Pulse Pulse Sweep PulseWord.Algebra Set Filter
open scoped ENNReal Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Ω : H} {M : Set ℂ → VonNeumannAlgebra H} {F : VonNeumannAlgebra H}
    {R L m d e x c : ℝ} {j : ℕ} {B : Set ℂ} {g : ℝ → ℝ}

def FiniteBuffered (Ω : H) (M : Set ℂ → VonNeumannAlgebra H) (j : ℕ) (S c : ℝ) : Prop :=
  ∀ {L m d e : ℝ} {X Y A B₁ B : Set ℂ}, 0 < L → 0 < m → m ≤ d → 0 < e → e < S →
    2*S*e < m^2 → IsOpen X → IsOpen Y → IsOpen A → A.Nonempty →
    IsOpen B₁ → B₁.Nonempty → IsOpen B → Bornology.IsBounded B →
    closure X ⊆ Y → closure Y ⊆ B₁ → closure B₁ ⊆ B →
    closure X ⊆ slice L m d e → closure (capWindow (2*S) L) ⊆ A →
    capWindow (2*S) L ⊆ B → B ⊆ above 0 → Disjoint (prior d e) B →
    mutualInfo Ω (M X) (M A).commutant - mutualInfo Ω (M Y) (M B₁).commutant ≤
      (1+L/((1/2)^j*S))*c

def FiniteAdjacent (Ω : H) (M : Set ℂ → VonNeumannAlgebra H) (j : ℕ) (R c : ℝ) : Prop :=
  ∀ {L m d e : ℝ} {B : Set ℂ}, 0 < L → 0 < m → m ≤ d → 0 < e → e < R →
    2*R*e < m^2 → IsOpen B → Bornology.IsBounded B → B ⊆ above 0 →
    capWindow (2*R) L ⊆ B → Disjoint (prior d e) B →
    chargeAt Ω (M B).commutant (M (capWindow (2*R) L)).commutant
      (M (slice L m d e)) ≤ ENNReal.ofReal ((1+L/((1/2)^j*R))*c)

theorem finiteAdjacent_of_buffered [TopologicalSpace.SeparableSpace H]
    (v : Vacuum Ω) (hp : PlanarLocal M) (hv : PlanarRigid Ω M)
    (hc : CircleCover M 1) (hf : ExteriorFinite Ω M) (ho : OpenLimit M)
    (h : ∀ κ : ℝ, 0 < κ → ∃ S ∈ Ioo (R-κ) R, 0 < S ∧
      FiniteBuffered Ω M j S (g S) ∧ |g S-g R| < κ) :
    FiniteAdjacent Ω M j R (g R) := by
  intro L m d e B hL hm hd he hr hsq hb hk hu hi hdj
  have hR := he.trans hr
  have hsl : IsOpen (slice L m d e) := by simpa only [atX_zero] using Strip.open_slice 0 L m d e
  have hsb : Bornology.IsBounded (slice L m d e) := by
    simpa only [atX_zero] using Strip.bounded_slice 0 L m d e
  have hA := open_capWindow (2*R) L
  have hn := cap_nonempty hR hL
  apply charge_of_nested v hp hc hf ho hsl hsb hA hn
    ((slice_subset hd).trans (shallow_inside hm hr)) hi hb
  intro X Y B₁ hx hy hb₁ hn₁ hxy hye hy₁ h₁
  have hx' := hsb.subset ((subset_closure.trans hxy).trans (subset_closure.trans hye))
  obtain ⟨δ,hδ,ht⟩ := down_inside hy hx' hxy
  by_contra! hbad
  let D := mutualInfo Ω (M X) (M (capWindow (2*R) L)).commutant -
    mutualInfo Ω (M Y) (M B₁).commutant
  let price (p : ℝ × ℝ) := (1+L/((1/2)^j*p.1))*p.2
  have hcont : ContinuousAt price (R,g R) := by
    have hne : (1/2:ℝ)^j*(R,g R).1 ≠ 0 := mul_ne_zero (by positivity) hR.ne'
    unfold price
    fun_prop (disch := exact hne)
  obtain ⟨ε,hε,hh⟩ := Metric.eventually_nhds_iff.mp
    (hcont.eventually (gt_mem_nhds (show price (R,g R) < D from hbad)))
  obtain ⟨S,hs,_,hsb',hg⟩ := h (min δ (min (R-e) ε))
    (lt_min hδ (lt_min (sub_pos.mpr hr) hε))
  obtain ⟨hδ',hκ'⟩ := lt_min_iff.mp (sub_lt_comm.mp hs.1)
  have hse : e < S := by linarith only [(lt_min_iff.mp hκ').1]
  have hsq' : 2*S*e < m^2 := by
    linarith only [hsq,mul_lt_mul_of_pos_right hs.2 he]
  have hxy' := ht (R-S) (sub_pos.mpr hs.2) hδ'
  have hd' := hsb' hL hm hd he hse hsq' (down_open (R-S) hx) hy
    (down_open (R-S) hA) (down_nonempty (R-S) hn) hb₁ hn₁ hb hk
    hxy' hy₁ h₁ (hxy'.trans (subset_closure.trans hye)) (cap_closure_down hs.2)
    ((cap_mono hs.2.le).trans hi) hu hdj
  rw [down_info v.unit hv hx hx' hA (window_cap R L).bounded] at hd'
  have hu' : dist (S,g S) (R,g R) < ε := by
    rw [Prod.dist_eq,max_lt_iff,Real.dist_eq,Real.dist_eq,abs_sub_comm S R,
      abs_of_pos (sub_pos.mpr hs.2)]
    exact ⟨(lt_min_iff.mp hκ').2,(lt_min_iff.mp (lt_min_iff.mp hg).2).2⟩
  exact (show D < D from hd'.trans_lt (hh hu')).false

theorem FiniteAdjacent.read (h : FiniteAdjacent Ω M j R c) (hΩ : ‖Ω‖ = 1)
    (hv : PlanarRigid Ω M) (hc : 0 ≤ c) (hL : 0 < L) (hm : 0 < m)
    (hd : m ≤ d) (he : 0 < e) (hr : e < R) (hsq : 2*R*e < m^2)
    (hb : IsOpen B) (hk : Bornology.IsBounded B) (hu : B ⊆ above 0)
    (hi : atX x (capWindow (2*R) L) ⊆ B) (hp : Disjoint (atX x (prior d e)) B)
    (hf : Factor F) (hF : F ≤ M (atX x (slice L m d e))) :
    mutualInfo Ω F (M (atX x (capWindow (2*R) L))).commutant -
      mutualInfo Ω F (M B).commutant ≤ (1+L/((1/2)^j*R))*c := by
  have hR := he.trans hr
  apply (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
  apply (change_le hf hF _ _ _).trans
  have ho : IsOpen (slice L m d e) := by simpa only [atX_zero] using Strip.open_slice 0 L m d e
  have hh : Bornology.IsBounded (slice L m d e) := by
    simpa only [atX_zero] using Strip.bounded_slice 0 L m d e
  rw [shift_charge hΩ hv (open_capWindow _ _) (window_cap R L).bounded hb hk ho hh]
  apply h hL hm hd he hr hsq (atX_open _ hb)
    (window_atX _ ⟨hb.measurableSet,hk⟩).bounded (shifted_below _ hu)
  · intro z hz
    apply hi
    simpa [atX] using hz
  · apply disjoint_left.mpr
    intro z hz hw
    apply disjoint_left.mp hp _ hw
    simpa [atX] using hz

end UniqueCFT.Entropy.Isolated
end
