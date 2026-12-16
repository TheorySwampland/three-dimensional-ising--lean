module

public import UniqueCFT.Entropy.Isolated.Bound
public import UniqueCFT.Entropy.Isolated.Open
public import UniqueCFT.Entropy.Isolated.LatticeCap
public import UniqueCFT.Entropy.Isolated.StripRegion
import Mathlib.Tactic.Positivity

/-!
# The adjacent-window reading

Only bounded windows enter the one-period lattice comparison. The
larger window may be off centre. A single rigid change of frame moves
the conditioning and testing algebras together.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Isolated

open Geometry.Pulse Geometry.Wedge Pulse Sweep PulseWord.Algebra Set Filter
open scoped Topology ENNReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Ω : H} {M : Set ℂ → VonNeumannAlgebra H} {F : VonNeumannAlgebra H}
    {B : Set ℂ} {L m d e R x c : ℝ}

def Adjacent (Ω : H) (M : Set ℂ → VonNeumannAlgebra H) (R c : ℝ) : Prop :=
  ∀ {L m d e : ℝ} {B : Set ℂ}, 0 < L → 0 < m → m ≤ d → 0 < e → e < R →
    2*R*e < m^2 → IsOpen B → Bornology.IsBounded B → B ⊆ above 0 →
    capWindow (2*R) L ⊆ B → Disjoint (prior d e) B →
    chargeAt Ω (M B).commutant (M (capWindow (2*R) L)).commutant
      (M (slice L m d e)) ≤ ENNReal.ofReal (L*c)

theorem shifted_below (x : ℝ) {A : Set ℂ} (h : A ⊆ above 0) : atX x A ⊆ above 0 := by
  intro z hz
  simpa only [above,mem_ofPred_eq,Complex.sub_im,Complex.ofReal_im,sub_zero]
    using h (show z - (x:ℂ) ∈ A from hz)

theorem atX_inv (x : ℝ) (A : Set ℂ) : atX x (atX (-x) A) = A := by
  ext z
  simp [atX]

theorem shift_charge (hΩ : ‖Ω‖ = 1) (hv : PlanarRigid Ω M)
    {A E : Set ℂ} (ha : IsOpen A) (ha' : Bornology.IsBounded A)
    (hb : IsOpen B) (hb' : Bornology.IsBounded B) (he : IsOpen E) (he' : Bornology.IsBounded E)
    (x : ℝ) :
    chargeAt Ω (M B).commutant (M (atX x A)).commutant (M (atX x E)) =
      chargeAt Ω (M (atX (-x) B)).commutant (M A).commutant (M E) := by
  obtain ⟨u,hu,hm⟩ := hv.translate (-x)
  have ht (X : Set ℂ) (ho : IsOpen X) (hk : Bornology.IsBounded X) :
      M (atX x X) = conjugate u (M X) := by
    simpa only [atX,preimage,Complex.ofReal_neg,← sub_eq_add_neg] using hm X ho hk
  have h₁ := ht _ (atX_open (-x) hb) (window_atX (-x) ⟨hb.measurableSet,hb'⟩).bounded
  rw [atX_inv] at h₁
  have hd := chargeAt_conjugate u hΩ (M (atX (-x) B)).commutant (M A).commutant (M E)
  rw [hu,← conjugate_commutant,← conjugate_commutant,← h₁,← ht A ha ha',← ht E he he'] at hd
  exact hd

theorem Adjacent.read (h : Adjacent Ω M R c) (hΩ : ‖Ω‖ = 1) (hv : PlanarRigid Ω M)
    (hc : 0 ≤ c) (hL : 0 < L) (hm : 0 < m) (hd : m ≤ d) (he : 0 < e) (hr : e < R)
    (hsq : 2*R*e < m^2) (hb : IsOpen B) (hk : Bornology.IsBounded B) (hu : B ⊆ above 0)
    (hi : atX x (capWindow (2*R) L) ⊆ B) (hp : Disjoint (atX x (prior d e)) B)
    (hf : Factor F) (hF : F ≤ M (atX x (slice L m d e))) :
    mutualInfo Ω F (M (atX x (capWindow (2*R) L))).commutant -
      mutualInfo Ω F (M B).commutant ≤ L*c := by
  apply (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hL.le hc)).mp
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
