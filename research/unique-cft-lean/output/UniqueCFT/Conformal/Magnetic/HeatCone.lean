module

public import UniqueCFT.Conformal.Domain.FutureCone
public import UniqueCFT.Analysis.Modular.Limit.Decreasing

/-! One-sided stability need not be assumed for a larger future algebra.
Intersect all of its translates towards the past. The result still
contains the magnetic future algebra, still has cyclic commutant, and
is stable under every motion preserving the larger algebra and rescaling
translations by a positive factor. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Magnetic

open QFTInfra.Foundation QFTInfra.WightmanAxiom GNS.Spectrum Geometry.Wedge

variable {R : WightmanFamily 2}

def timeMotion (R : WightmanFamily 2) (t : ℝ) : Motion (GNS.space R) :=
  GNS.translationUnitary R (t • Diamond.time)

theorem timeMotion_add (R : WightmanFamily 2) (t s : ℝ) :
    timeMotion R (t+s) = timeMotion R t * timeMotion R s := by
  rw [timeMotion, add_smul, GNS.translationUnitary_add]
  rfl

theorem timeMotion_zero (R : WightmanFamily 2) : timeMotion R 0 = 1 := by
  apply LinearIsometryEquiv.ext
  intro x
  rw [timeMotion, zero_smul, GNS.translationUnitary_apply, GNS.translation_zero, one_apply_eq_self]
  rfl

def pastIntersection (M : VonNeumannAlgebra (GNS.space R)) : VonNeumannAlgebra (GNS.space R) :=
  Modular.intersection fun t : Set.Iic (0 : ℝ) => conjugate (timeMotion R t) M

variable {M N : VonNeumannAlgebra (GNS.space R)}

theorem pastIntersection_le (M : VonNeumannAlgebra (GNS.space R)) (t : ℝ) (ht : t ≤ 0) :
    pastIntersection M ≤ conjugate (timeMotion R t) M := by
  intro X hX
  exact (StarSubalgebra.mem_iInf (S := fun r : Set.Iic (0 : ℝ) =>
    (conjugate (timeMotion R r) M).toStarSubalgebra)).mp hX ⟨t,ht⟩

theorem le_pastIntersection (h : ∀ t : ℝ, t ≤ 0 → N ≤ conjugate (timeMotion R t) M) :
    N ≤ pastIntersection M := by
  intro X hX
  exact (StarSubalgebra.mem_iInf (S := fun r : Set.Iic (0 : ℝ) =>
    (conjugate (timeMotion R r) M).toStarSubalgebra)).mpr fun t => h t t.property hX

theorem future_le_pastIntersection (hM : futureAlgebra R ≤ M) :
    futureAlgebra R ≤ pastIntersection M := by
  refine le_pastIntersection fun t ht => le_trans ?_ (conjugate_mono (timeMotion R t) hM)
  unfold futureAlgebra timeMotion
  rw [Edge.localAlg_translation]
  apply Edge.localAlg_mono
  intro x hx
  exact ⟨_, future_add_time hx (neg_nonneg.mpr ht), by simp [neg_smul]⟩

theorem pastIntersection_cyclic (hc : Modular.Cyclic M.commutant (GNS.vacuum R)) :
    Modular.Cyclic (pastIntersection M).commutant (GNS.vacuum R) := by
  have hle : pastIntersection M ≤ M := by
    simpa only [timeMotion_zero, conjugate_one] using pastIntersection_le M 0 le_rfl
  have hd : M.commutant ≤ (pastIntersection M).commutant := by
    intro X hX
    exact VonNeumannAlgebra.mem_commutant_iff.mpr fun A hA =>
      VonNeumannAlgebra.mem_commutant_iff.mp hX A (hle hA)
  intro x
  refine closure_mono ?_ (hc x)
  rintro _ ⟨A,rfl⟩
  exact ⟨⟨A.val,hd A.property⟩,rfl⟩

private theorem le_conjugate_iff {U : Motion (GNS.space R)} :
    N ≤ conjugate U M ↔ conjugate U⁻¹ N ≤ M := by
  rw [conjugate_le, inv_inv]

theorem pastIntersection_stable (M : VonNeumannAlgebra (GNS.space R)) :
    PastStable (Edge.clock R) (pastIntersection M) := by
  intro t ht X hX
  let U := timeMotion R t
  have hi : pastIntersection M ≤ conjugate U (pastIntersection M) := by
    apply le_conjugate_iff.mpr
    refine le_pastIntersection fun s hs => ?_
    rw [conjugate_le, inv_inv, ← conjugate_mul]
    exact (timeMotion_add R t s ▸ pastIntersection_le M (t+s) (add_nonpos ht hs))
  have hy : U.conjStarAlgEquiv X ∈ (conjugate U (pastIntersection M)).commutant := by
    rw [conjugate_commutant, mem_conjugate, StarAlgEquiv.symm_apply_apply]
    exact hX
  have hz : U.conjStarAlgEquiv X ∈ (pastIntersection M).commutant :=
    VonNeumannAlgebra.mem_commutant_iff.mpr fun A hA =>
      VonNeumannAlgebra.mem_commutant_iff.mp hy A (hi hA)
  change (GNS.translation R (t • Diamond.time)).comp
    (X.comp (GNS.translation R ((-t) • Diamond.time))) ∈ _
  rw [neg_smul]
  exact hz

theorem conjugate_pastIntersection {V : Motion (GNS.space R)} {r : ℝ} (hr : 0 < r)
    (ht : ∀ x ξ, V (GNS.translation R x ξ) = GNS.translation R (r • x) (V ξ))
    (hs : conjugate V M = M) :
    conjugate V (pastIntersection M) = pastIntersection M := by
  have he (t : ℝ) : V * timeMotion R t = timeMotion R (r*t) * V := by
    rw [timeMotion, timeMotion, ← smul_smul]
    exact LinearIsometryEquiv.ext fun x => ht _ x
  have hc (t : ℝ) : conjugate V (conjugate (timeMotion R t) M) =
      conjugate (timeMotion R (r*t)) M := by
    rw [← conjugate_mul, he, conjugate_mul, hs]
  apply le_antisymm
  · refine le_pastIntersection fun t ht' => ?_
    have h := conjugate_mono V
      (pastIntersection_le M (t/r) (div_nonpos_of_nonpos_of_nonneg ht' hr.le))
    rwa [hc, mul_div_cancel₀ _ hr.ne'] at h
  · apply le_conjugate_iff.mpr
    refine le_pastIntersection fun t ht' => ?_
    rw [conjugate_le, inv_inv, hc]
    exact pastIntersection_le M _ (mul_nonpos_of_nonneg_of_nonpos hr.le ht')

end UniqueCFT.Magnetic
end
