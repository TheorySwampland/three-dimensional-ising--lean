module

public import UniqueCFT.Lattice.Report.Arc.Far.Improved
public import UniqueCFT.Lattice.Report.Arc.Far.Tail
import Mathlib.Tactic.Positivity

/-! Turn a strict power for every individual test into a common
power and a single rapid-localization seminorm. Components over the
coefficient algebra cost only a finite sum. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Arc.Far

open QFTModel.Ising3D Null Rigidity.Profile Separation TopologicalSpace
open scoped Classical TensorProduct

variable {B Y : Type} [CommRing B] [Algebra ℝ B] [FiniteDimensional ℝ B]
    {ℓ : Local B Y →ₗ[B] B} {V : Local B Y} {d : ℝ} {l : B →ₗ[ℝ] ℝ}

theorem tail_gauge (hℓ : MeanContinuous ℓ)
    (h : ∀ J, Beyond d (fun z => l (ℓ (prod B Y J (shiftA B Y z V))))) (c : B) :
    ∃ r > d, ∃ p : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ f : ↥(localized Y), ∀ z : Site,
      1 ≤ ‖realPoint z‖ →
      ‖realPoint z‖^r * |l (ℓ (prod B Y (c ⊗ₜ[ℝ] f) (shiftA B Y z V)))| ≤ C * gauge p f := by
  let _ := localTopology Y
  have : IsCompletelyMetrizableSpace ↥(localized Y) := local_complete Y
  have : IsTopologicalAddGroup ↥(localized Y) := (local_withSeminorms Y).isTopologicalAddGroup
  have : ContinuousSMul ℝ ↥(localized Y) := (local_withSeminorms Y).continuousSMul
  let F := fun z : Site => pairRead ℓ l c (shiftA B Y z V)
  have hF (z) : Continuous (F z) := pairRead_continuous hℓ l c _
  obtain ⟨r,hr,hu⟩ := uniform_exponent F hF (d := d) (fun x => h (c ⊗ₜ[ℝ] x))
  let T := {z : Site // 1 ≤ ‖realPoint z‖}
  let N := fun z : T => (normSeminorm ℝ ℝ).comp (‖realPoint z.val‖^r • F z.val)
  have he (z : T) (f : ↥(localized Y)) :
      N z f = ‖realPoint z.val‖^r * |F z.val f| := by
    change ‖‖realPoint z.val‖^r • F z.val f‖ = _
    rw [norm_smul,Real.norm_of_nonneg (by positivity),Real.norm_eq_abs]
  have hb : BddAbove (Set.range N) := by
    rw [Seminorm.bddAbove_range_iff]
    intro f
    obtain ⟨C,hc⟩ := hu f
    exact ⟨C,by rintro _ ⟨z,rfl⟩; exact (he _ _).trans_le (hc z.val z.property)⟩
  have ht : ∀ z, Continuous (N z) := fun z =>
    ((continuous_const (y := ‖realPoint z.val‖^r)).smul (hF z.val)).norm
  have hn : Continuous (⨆ z, N z : Seminorm ℝ ↥(localized Y)) := by
    rw [Seminorm.coe_iSup_eq hb]
    exact Seminorm.continuous_iSup N ht hb
  obtain ⟨s,C,_,hc⟩ := Seminorm.bound_of_continuous (local_withSeminorms Y) _ hn
  have hp : s.sup (gauge (Y := Y)) ≤ gauge (s.sup id) :=
    Finset.sup_le fun n hn f => gauge_mono f (Finset.le_sup (f := id) hn)
  refine ⟨r,hr,s.sup id,C,C.coe_nonneg,fun f z hz => ?_⟩
  exact (he ⟨z,hz⟩ f).symm.trans_le (((le_ciSup hb (⟨z,hz⟩ : T)) f).trans
    ((hc f).trans (mul_le_mul_of_nonneg_left (hp f) C.coe_nonneg)))

theorem tail_family {ι : Type*} {s : Scale ι} {J : ι → Local B Y}
    (hℓ : MeanContinuous ℓ)
    (h : ∀ J, Beyond d (fun z => l (ℓ (prod B Y J (shiftA B Y z V)))))
    (hJ : s.coarse.Rows J) :
    Tail s d (fun i z => l (ℓ (prod B Y (J i) (shiftA B Y z V)))) := by
  let b := Module.finBasis ℝ B
  let F := fun j i z =>
    l (ℓ (prod B Y (b j ⊗ₜ[ℝ] coefficient (b.coord j) (J i)) (shiftA B Y z V)))
  have hf (j) : Tail s d (F j) := by
    obtain ⟨r,hr,p,C,_,hc⟩ := tail_gauge hℓ h (b j)
    obtain ⟨q,K,hK,hk⟩ := Scale.coarse_iff.mp ((hJ (b.coord j) p).const_mul C)
    refine ⟨r,hr,q,K,hK,fun i z hz => ?_⟩
    rw [Real.norm_eq_abs]
    exact (hc _ z hz).trans ((le_abs_self _).trans (hk i))
  have hh := Tail.sum (u := F) (S := Finset.univ) fun j _ => hf j
  simpa only [F,← map_sum,← LinearMap.sum_apply,reassemble] using hh

end UniqueCFT.Report.Arc.Far
end
