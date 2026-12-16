module

public import UniqueCFT.Entropy.Isolated.Adjacent
public import UniqueCFT.Entropy.Isolated.Extension
public import UniqueCFT.Entropy.Isolated.Inset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Removing the four interior collars

The positive reading uses a slightly smaller mark, in a translated
copy of the desired cap. The larger exclusion window stays fixed.
A left approximation of the radius and of its numerical cost suffices.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Isolated

open Geometry.Pulse Geometry.Wedge Pulse Sweep PulseWord.Algebra Set
open scoped ENNReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Ω : H} {M : Set ℂ → VonNeumannAlgebra H} {X A : Set ℂ} {R : ℝ} {g : ℝ → ℝ}

/-- All windows in this comparison are bounded and the trials are
strictly separated from the relevant boundaries. -/
def Buffered (Ω : H) (M : Set ℂ → VonNeumannAlgebra H) (S c : ℝ) : Prop :=
  ∀ {L m d e : ℝ} {X Y A B₁ B : Set ℂ}, 0 < L → 0 < m → m ≤ d → 0 < e → e < S →
    2*S*e < m^2 → IsOpen X → IsOpen Y → IsOpen A → A.Nonempty →
    IsOpen B₁ → B₁.Nonempty → IsOpen B → Bornology.IsBounded B →
    closure X ⊆ Y → closure Y ⊆ B₁ → closure B₁ ⊆ B →
    closure X ⊆ slice L m d e → closure (capWindow (2*S) L) ⊆ A →
    capWindow (2*S) L ⊆ B → B ⊆ above 0 → Disjoint (prior d e) B →
    mutualInfo Ω (M X) (M A).commutant - mutualInfo Ω (M Y) (M B₁).commutant ≤ L*c

theorem down_info (hΩ : ‖Ω‖ = 1) (hv : PlanarRigid Ω M)
    (hx : IsOpen X) (hx' : Bornology.IsBounded X) (ha : IsOpen A)
    (ha' : Bornology.IsBounded A) (s : ℝ) :
    mutualInfo Ω (M (down s X)) (M (down s A)).commutant =
      mutualInfo Ω (M X) (M A).commutant := by
  obtain ⟨u,hu,hm⟩ := hv 1 (-((s:ℂ)*Complex.I))
  have ht (Y : Set ℂ) (ho : IsOpen Y) (hk : Bornology.IsBounded Y) :
      M (down s Y) = conjugate u (M Y) := by
    simpa only [down,rotation_apply,Circle.coe_one,one_mul,sub_neg_eq_add] using hm Y ho hk
  rw [ht X hx hx',ht A ha ha',conjugate_commutant]
  simpa only [hu] using mutualInfo_conjugate u hΩ (M X) (M A).commutant

theorem adjacent_of_buffered [TopologicalSpace.SeparableSpace H]
    (v : Vacuum Ω) (hp : PlanarLocal M) (hv : PlanarRigid Ω M)
    (hc : CircleCover M 1) (hf : ExteriorFinite Ω M) (ho : OpenLimit M)
    (h : ∀ κ : ℝ, 0 < κ → ∃ S ∈ Ioo (R-κ) R, 0 < S ∧
      Buffered Ω M S (g S) ∧ |g S-g R| < κ) :
    Adjacent Ω M R (g R) := by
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
  have ht' : 0 < D/L-g R := sub_pos.mpr ((lt_div_iff₀' hL).mpr hbad)
  obtain ⟨S,hs,_,hsb',hg⟩ := h (min δ (min (R-e) (D/L-g R)))
    (lt_min hδ (lt_min (sub_pos.mpr hr) ht'))
  have hκ := sub_lt_comm.mp hs.1
  obtain ⟨hδ',hκ'⟩ := lt_min_iff.mp hκ
  have hse : e < S := by linarith only [(lt_min_iff.mp hκ').1]
  have hsq' : 2*S*e < m^2 := by
    linarith only [hsq,mul_lt_mul_of_pos_right hs.2 he]
  have hxy' := ht (R-S) (sub_pos.mpr hs.2) hδ'
  have hd' := hsb' hL hm hd he hse hsq' (down_open (R-S) hx) hy
    (down_open (R-S) hA) (down_nonempty (R-S) hn) hb₁ hn₁ hb hk
    hxy' hy₁ h₁ (hxy'.trans (subset_closure.trans hye)) (cap_closure_down hs.2)
    ((cap_mono hs.2.le).trans hi) hu hdj
  rw [down_info v.unit hv hx hx' hA (window_cap R L).bounded] at hd'
  have hu' := (abs_lt.mp hg).2.trans_le
    ((min_le_right _ _).trans (min_le_right _ _))
  exact (show D < D from hd'.trans_lt
    ((lt_div_iff₀' hL).mp (by linarith only [hu']))).false

end UniqueCFT.Entropy.Isolated
end
