module

public import UniqueCFT.Model.Report.JetChart
public import UniqueCFT.Lattice.Report.Arc.TaylorCompose
public import UniqueCFT.Lattice.Report.Projection.ReadPull

/-! For an invariant arc and a fixed direction the input rotation
disappears. Only three microscopic coordinates are needed for the
output rotation. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Radial.JetChart

open Filter Null QFTModel.Ising3D Arc
open scoped TensorProduct Topology

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {n : ℕ} {w : Weight} {a : P.menu.A}
    {D : Step P n w a} {B : BlockMap P n w a D.slot D.parameter}
    {q₀ : Space P.menu.A} (M : JetChart D B q₀)
    {A : Type} [CommRing A] [Algebra ℝ A] [FiniteDimensional ℝ A]
    (b : Base A) (q : A ⊗[ℝ] M.E)

set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 800000

theorem coordinate_projection' (hq : coefficient b.residue.toLinearMap q = M.x)
    (hr : M.rotate.toLinearMap.baseChange A q = q) (h : M.E)
    (z : Site → P.menu.A) :
    let F := fun t => taylor b q (fun u => read w t (M.J (fderiv ℝ M.raw u (M.rotate h))))
    taylor b q (fun u => read w z (M.J (fderiv ℝ M.R u h))) =
      (1/2:ℝ) • (F z + (F (P.menu.flip ∘ z) - F (P.menu.flip ∘ Function.update z 0 a))) := by
  intro F
  have hf : M.rotate M.x = M.x := by
    simpa only [coefficient_baseChange,ContinuousLinearMap.coe_coe,hq] using
      congrArg (coefficient b.residue.toLinearMap) hr
  let T (u : M.E) := fderiv ℝ M.raw u (M.rotate h)
  have ht : AnalyticAt ℝ T M.x :=
    ((ContinuousLinearMap.apply ℝ M.E (M.rotate h)).analyticAt _).comp M.raw_analytic.fderiv
  let g (u : M.E) := read w z (M.J (M.rotate (T u)))
  have hg : AnalyticAt ℝ g (M.rotate (coefficient b.residue.toLinearMap q)) := by
    rw [hq,hf]
    exact ((read w z).analyticAt _).comp ((M.J.analyticAt _).comp
      ((M.rotate.analyticAt _).comp ht))
  have hu : AnalyticAt ℝ M.raw (M.rotate M.x) := by rw [hf]; exact M.raw_analytic
  have he : (fun u => read w z (M.J (fderiv ℝ M.R u h))) =ᶠ[𝓝 M.x] g ∘ M.rotate := by
    filter_upwards [(M.rotate.continuous.tendsto M.x).eventually hu.eventually_analyticAt] with u hu
    have hc := (M.rotate.hasFDerivAt.comp u
      (hu.differentiableAt.hasFDerivAt.comp u M.rotate.hasFDerivAt)).fderiv
    rw [M.formula,hc,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply]
    rfl
  have he' : (fun u => read w z (M.J (fderiv ℝ M.R u h))) =ᶠ[
      𝓝 (coefficient b.residue.toLinearMap q)] g ∘ M.rotate := by rwa [hq]
  rw [taylor_congr b q he',taylor_comp b q M.rotate hg,hr]
  let S (t : Site → P.menu.A) (u : M.E) := read w t (M.J (T u))
  have ha (t) : AnalyticAt ℝ (S t) (coefficient b.residue.toLinearMap q) := by
    rw [hq]
    exact ((read w t).analyticAt _).comp ((M.J.analyticAt _).comp ht)
  let y := P.menu.flip ∘ z
  let y' := P.menu.flip ∘ Function.update z 0 a
  have hg' : g = fun u => (1/2:ℝ) • (S z u + (S y u - S y' u)) := by
    funext u
    unfold g
    rw [M.rotate_embed,Projection.read_symmetry]
  rw [hg',taylor_smul b q (1/2) (f := fun u => S z u + (S y u - S y' u))
    ((ha z).add ((ha y).sub (ha y'))),
    taylor_add b q (g := fun u => S y u - S y' u) (ha z) ((ha y).sub (ha y')),
    taylor_sub b q (ha y) (ha y')]

theorem coordinate_projection (hq : coefficient b.residue.toLinearMap q = M.x)
    (hr : M.rotate.toLinearMap.baseChange A q = q) (h : M.E) (hh : M.rotate h = h)
    (z : Site → P.menu.A) :
    let F := fun t => taylor b q (fun u => read w t (M.J (fderiv ℝ M.raw u h)))
    taylor b q (fun u => read w z (M.J (fderiv ℝ M.R u h))) =
      (1/2:ℝ) • (F z + (F (P.menu.flip ∘ z) - F (P.menu.flip ∘ Function.update z 0 a))) := by
  simpa only [hh] using M.coordinate_projection' b q hq hr h z

theorem coordinate_rotated' (hq : coefficient b.residue.toLinearMap q = M.x)
    (hr : M.rotate.toLinearMap.baseChange A q = q) (h : M.E)
    (l : A →ₗ[ℝ] ℝ) (z : Site → P.menu.A) :
    let F := fun j t => taylor b (M.J.toLinearMap.baseChange A q)
      (fun u => fderiv ℝ (D.trial (8*j) t) u (M.J (M.rotate h)))
    Tendsto (fun j => l ((1/2:ℝ) • (F j z + (F j (P.menu.flip ∘ z) -
      F j (P.menu.flip ∘ Function.update z 0 a))))) M.U
      (𝓝 (l (taylor b q (fun u => read w z (M.J (fderiv ℝ M.R u h)))))) := by
  intro F
  rw [M.coordinate_projection' b q hq hr h z]
  simp only [map_smul,map_add,map_sub,smul_eq_mul]
  have ht := M.coordinate_limit b q hq (M.rotate h) l
  exact ((ht z).add ((ht _).sub (ht _))).const_mul _

theorem coordinate_rotated (hq : coefficient b.residue.toLinearMap q = M.x)
    (hr : M.rotate.toLinearMap.baseChange A q = q) (h : M.E) (hh : M.rotate h = h)
    (l : A →ₗ[ℝ] ℝ) (z : Site → P.menu.A) :
    let F := fun j t => taylor b (M.J.toLinearMap.baseChange A q)
      (fun u => fderiv ℝ (D.trial (8*j) t) u (M.J h))
    Tendsto (fun j => l ((1/2:ℝ) • (F j z + (F j (P.menu.flip ∘ z) -
      F j (P.menu.flip ∘ Function.update z 0 a))))) M.U
      (𝓝 (l (taylor b q (fun u => read w z (M.J (fderiv ℝ M.R u h)))))) := by
  simpa only [hh] using M.coordinate_rotated' b q hq hr h l z

end UniqueCFT.Report.Radial.JetChart
end
