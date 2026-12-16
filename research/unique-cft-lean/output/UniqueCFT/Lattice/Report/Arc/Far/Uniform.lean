module

public import UniqueCFT.Lattice.Report.Arc.Far.VacuumDecay
public import UniqueCFT.Lattice.Report.Arc.Far.OuterMark
import NonzeroQFT.AtlasUpperCubeGeometry
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A common fourth inverse power for arbitrary outer readings.
Uniform boundedness permits the gauge of the outer test to be
chosen before its translations and its finite-dimensional scaling. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Arc.Far

open QFTModel.Ising3D Null Rigidity.Profile Separation TopologicalSpace
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius)
open scoped Classical TensorProduct

theorem Beyond.fourth {f : Site → ℝ} (hf : Beyond 4 f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z, ‖realPoint z‖^4 * |f z| ≤ C := by
  obtain ⟨s,hs,K,hK,hf⟩ := hf
  refine ⟨K,hK,fun z => ?_⟩
  by_cases hz : 1 ≤ ‖realPoint z‖
  · have hp := zero_lt_one.trans_le hz
    have ht := Beyond.weaken hs.le hK hf z hz
    rw [Real.norm_eq_abs,Real.rpow_neg hp.le,
      show ‖realPoint z‖^(4:ℝ) = ‖realPoint z‖^4 by norm_cast,←div_eq_mul_inv,
      le_div_iff₀' (by positivity)] at ht
    exact ht
  have he : latticeRadius z = 0 := by
    rw [real_norm] at hz
    have h : ¬1 ≤ latticeRadius z := fun h => hz (by exact_mod_cast h)
    omega
  rw [real_norm,he,Nat.cast_zero,zero_pow (by decide : 4 ≠ 0),zero_mul]
  exact hK

variable {B Y : Type} [CommRing B] [Algebra ℝ B] [FiniteDimensional ℝ B]
    {ℓ : Local B Y →ₗ[B] B} {V : Local B Y}

def Fourth (ℓ : Local B Y →ₗ[B] B) (V : Local B Y) : Prop :=
  ∀ (J : Local B Y) (l : B →ₗ[ℝ] ℝ), Beyond 4 (fun z : Site =>
    l (ℓ (prod B Y J (shiftA B Y z V))))

theorem Fourth.gauge_bound (h : Fourth ℓ V) (hℓ : MeanContinuous ℓ)
    (l : B →ₗ[ℝ] ℝ) (c : B) :
    ∃ p : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ f : ↥(localized Y), ∀ z : Site,
      ‖realPoint z‖^4 * |l (ℓ (prod B Y (c ⊗ₜ[ℝ] f) (shiftA B Y z V)))| ≤ C * gauge p f := by
  let _ := localTopology Y
  have : IsCompletelyMetrizableSpace ↥(localized Y) := local_complete Y
  have : IsTopologicalAddGroup ↥(localized Y) := (local_withSeminorms Y).isTopologicalAddGroup
  have : ContinuousSMul ℝ ↥(localized Y) := (local_withSeminorms Y).continuousSMul
  let F := fun z : Site => pairRead ℓ l c (shiftA B Y z V)
  let N := fun z => (normSeminorm ℝ ℝ).comp (‖realPoint z‖^4 • F z)
  have he (z : Site) (f : ↥(localized Y)) : N z f = ‖realPoint z‖^4 *
      |l (ℓ (prod B Y (c ⊗ₜ[ℝ] f) (shiftA B Y z V)))| := by
    change ‖‖realPoint z‖^4 • F z f‖ = _
    rw [norm_smul,Real.norm_of_nonneg (by positivity),Real.norm_eq_abs]
    rfl
  have hb : BddAbove (Set.range N) := by
    rw [Seminorm.bddAbove_range_iff]
    intro f
    obtain ⟨C,_,hc⟩ := (h (c ⊗ₜ[ℝ] f) l).fourth
    refine ⟨C,?_⟩
    rintro _ ⟨z,rfl⟩
    dsimp only
    rw [he]
    exact hc z
  have ht : ∀ z, Continuous (N z) := fun z =>
    ((continuous_const (y := ‖realPoint z‖^4)).smul (pairRead_continuous hℓ l c (shiftA B Y z V))).norm
  have hn : Continuous (⨆ z, N z : Seminorm ℝ ↥(localized Y)) := by
    rw [Seminorm.coe_iSup_eq hb]
    exact Seminorm.continuous_iSup N ht hb
  obtain ⟨s,C,_,hu⟩ := Seminorm.bound_of_continuous (local_withSeminorms Y) _ hn
  let p := s.sup id
  have hv : s.sup (gauge (Y := Y)) ≤ gauge p :=
    Finset.sup_le fun j hj f => gauge_mono f (Finset.le_sup (f := id) hj)
  refine ⟨p,C,C.coe_nonneg,fun f z => ?_⟩
  rw [←he]
  exact ((le_ciSup hb z) f).trans ((hu f).trans
    (mul_le_mul_of_nonneg_left (hv f) C.coe_nonneg))

theorem Fourth.family {ι : Type*} {s : Scale ι} {J : ι → Local B Y}
    (h : Fourth ℓ V) (hℓ : MeanContinuous ℓ) (l : B →ₗ[ℝ] ℝ) (hJ : s.coarse.Rows J) :
    ∃ Q : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ i (z : Site),
      ‖realPoint z‖^4 * |l (ℓ (prod B Y (J i) (shiftA B Y z V)))| ≤ C * s.extent i ^ Q := by
  let b := Module.finBasis ℝ B
  let F := fun j (i : ι × Site) => ‖realPoint i.2‖^4 *
    l (ℓ (prod B Y (b j ⊗ₜ[ℝ] coefficient (b.coord j) (J i.1)) (shiftA B Y i.2 V)))
  have hf (j) : (s.pull (Prod.fst : ι × Site → ι)).coarse.Bound (F j) := by
    obtain ⟨p,C,_,hc⟩ := h.gauge_bound hℓ l (b j)
    refine (((hJ (b.coord j) p).const_mul C).pull Prod.fst).le fun i => ?_
    unfold F
    rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ ‖realPoint i.2‖^4)]
    exact hc _ _
  obtain ⟨Q,C,hC,hu⟩ := Scale.coarse_iff.mp (Scale.sum Finset.univ hf)
  refine ⟨Q,C,hC,fun i z => ?_⟩
  have ht := hu (i,z)
  simp only [F,←Finset.mul_sum,←map_sum,←LinearMap.sum_apply,reassemble,abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ ‖realPoint z‖^4)] at ht
  exact ht

end UniqueCFT.Report.Arc.Far
end
