module

public import UniqueCFT.Lattice.Strip.Window.Single.Prediction
public import UniqueCFT.Lattice.Strip.Window.Single.Insertion
public import UniqueCFT.Lattice.Strip.Window.Canonical
public import UniqueCFT.Lattice.Strip.Window.CoreAction

/-! Strong-star recovery of the physical resampling operator on one
copy of the actual spin field. The support block may be any finite
set eventually containing the reference window. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.StripWindow

open Entropy Filter MeasureTheory
open scoped Topology
open Kosaki QFTModel.Ising3D
open scoped Matrix Matrix.Norms.L2Operator

namespace Single

open Coupling (law globalGerm)
open Likelihood (sample sample_law FieldRatio)

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    (r : UniqueCFT.Transfer.Realization ν p a μ)
    {S V : ℕ → Finset PlaneSite} (hs : ∀ n, S n ⊆ V n) (hV : Germ.Exhausts a V)
    (u : Planar.Patch)

/-- Square-root correction for the given reference patch. -/
def correction : Plane μ →L[ℝ] Plane μ :=
  multiply (u.disk_ratio r).root_measurable ⟨_, .of_forall (u.disk_ratio r).root_bound⟩

theorem correction_ae (x : Plane μ) :
    (correction r u x).val =ᵐ[μ.toMeasure] fun z =>
      Real.sqrt ((u.canonical_density r z)⁻¹) * x.val z :=
  multiply_ae _ _ _

/-- The continuum operator used by all finite supports and volumes. -/
def update : Plane μ →L[ℝ] Plane μ :=
  (correction r u).comp ((region μ u.coreᶜ).starProjection.comp (correction r u))

def fitting (S : ℕ → Finset PlaneSite) (n : ℕ) := Patch.fit u r.limit.1 (S n) n

include hV in
theorem ratio_fit
    (hu : ∀ᶠ n in atTop, u.windowSites r.limit.1 n ⊆ S n) :
    let s := fitting r u S
    ∃ q : FieldRatio (planeLaw ν) (law μ) globalGerm Prod.fst (sample r)
      (fun n => (s n).sites) (fun n => (s n).ring)
      (fun n => (V n \ (s n).sites) \ (s n).ring),
      q.value = u.canonical_density r := by
  have h₁ := Patch.fit_sites u r.limit.1 hu
  have h₂ := Patch.fit_ring u r.limit.1 hu
  refine ⟨(u.canonical_ratio r hV).change h₁ h₂ ?_, rfl⟩
  filter_upwards [h₁, h₂] with n hn hn'
  change V n \ u.windowSites r.limit.1 n =
    (V n \ (Patch.fit u r.limit.1 (S n) n).sites) \ (Patch.fit u r.limit.1 (S n) n).ring
  rw [← hn, ← hn', Planar.Patch.ringSites]
  have h := u.coreSites_subset r.limit.1 n
  ext i
  grind

include hV in
theorem update_limit
    (hu : ∀ᶠ n in atTop, u.windowSites r.limit.1 n ⊆ S n)
    (f : ∀ n, Pattern (V n) → ℝ) (x : Plane μ)
    (hf : Tendsto (fun n => observe r n (V n) (f n)) atTop (𝓝 (embed μ x))) :
    Tendsto (fun n => observe r n (V n) (act ν (hs n)
      ((fitting r u S n).generator ν).matrix (f n))) atTop (𝓝 (embed μ (update r u x))) := by
  let s := fitting r u S
  let e := fun n => (s n).divide
  let P := fun n => (s n).prob ν
  let C := fun n => chart ν (hs n)
  let D := fun n => draw ν (sample_law r n) (V n)
  let F n := (V n \ (s n).sites) \ (s n).ring
  let d n z := Likelihood.ratio (planeLaw ν) (s n).sites (s n).ring (F n) (sample r n z)
  obtain ⟨q, hq⟩ := ratio_fit r hV u hu
  have he (n z) : Update.factor e P C D n z = Real.sqrt ((d n z)⁻¹) :=
    correction_read ν (hs n) (s n) (sample r n z)
  have hb : ∀ᶠ n in atTop, ∀ᵐ z ∂law μ, |Update.factor e P C D n z| ≤ Real.sqrt q.C := by
    filter_upwards [q.bound] with n hn
    refine .of_forall fun z => ?_
    rw [he, abs_of_nonneg (Real.sqrt_nonneg _)]
    apply Real.sqrt_le_sqrt
    have hd : 0 < d n z := Likelihood.ratio_pos (positive_planeLaw ν) _ _ _ _
    rw [inv_le_iff_one_le_mul₀ hd]
    exact (hn (s n).ring (sample r n z)).1
  let g := fun z : Coupling.Space => Real.sqrt ((u.canonical_density r z.1)⁻¹)
  have ht : TendstoInMeasure (law μ) (Update.factor e P C D) atTop g := by
    have hv := q.inverse_limit (fun n => (sample_law r n).measurable)
    rw [hq] at hv
    have hm n := (D n).measurable (Update.correction (e n) (P n) (C n))
    apply (exists_seq_tendstoInMeasure_atTop_iff
      (fun n => (hm n).aestronglyMeasurable)).mpr
    intro k hk
    obtain ⟨l, hl, hh⟩ := (hv.comp hk.tendsto_atTop).exists_seq_tendsto_ae
    exact ⟨l, hl, hh.mono fun z hz => hz.sqrt.congr fun n => (he _ _).symm⟩
  have hh : ∀ᶠ n in atTop, ∀ i, i ∈ (s n).sites ↔ Likelihood.planarPoint (a n) i ∈ u.core :=
    (Patch.fit_sites u _ hu).mono fun n hn i => by
      change i ∈ (Patch.fit u r.limit.1 (S n) n).sites ↔ _
      exact (congrArg (fun A : Finset PlaneSite => i ∈ A) hn.symm).to_iff.trans
        (u.mem_coreSites r.limit.1 n i)
  exact Update.resample_tendsto e P C D (fun n y i => ((s n).prob_pos ν y i).le)
    (fun n => (s n).sum_prob ν) (Real.sqrt_nonneg _) hb ht
    (patchLimit r hs hV s u.core_cover hh) (M := correction r u)
    (fun y => multiply_embed (u.disk_ratio r).root_measurable
      ⟨_, .of_forall (u.disk_ratio r).root_bound⟩ y)
    (f := fun n z _ => f n z) (x := x) hf

theorem update_approximation
    (hu : ∀ᶠ n in atTop, u.windowSites r.limit.1 n ⊆ S n) :
    Approximates r hs hV (fun n => ((fitting r u S n).generator ν).matrix) (update r u) := by
  have ht := strong_of_action r hs hV
    (fun n => ((fitting r u S n).generator ν).bound) (update_limit r hs hV u hu)
  refine ⟨ht, adjoint_action (coupling r hs hV) ht ?_⟩
  intro n
  rw [← MatrixRepresentation.transpose, ((fitting r u S n).generator ν).symm]

end Single

end UniqueCFT.StripWindow
end
