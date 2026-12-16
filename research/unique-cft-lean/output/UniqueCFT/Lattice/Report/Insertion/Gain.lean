module

public import UniqueCFT.Lattice.Report.Lift.Derivative
public import UniqueCFT.Lattice.Report.Speed.Bracket
public import UniqueCFT.Lattice.Report.Projection.Linear

/-! The gain correction to the vector derivative is a rank-one map.
The multiplier is the single-block derivative with the fine instrument
held fixed. Its expression uses the same physical posterior as the
translation sum. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Radial.Step

open QFTModel.Ising3D Filter
open scoped Classical

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {n : ℕ} {w : Weight} {a : P.menu.A} (D : Step P n w a)
    (u h : Space P.menu.A)

def slope (b : P.menu.A) (z : Site → P.menu.A) : ℝ :=
  let F : ℝ → ℝ := fun t => (D.rule.block n t P.menu.mark (fun i => z i.val)).mass b
  deriv F (D.gain u) / F (D.gain u)

theorem slope_reads (b : P.menu.A) : Reads (Seam.cell n 0) (D.slope u b) := by
  intro z z' hz
  have he : (fun i : Response.Block.Index n => z i.val) = fun i => z' i.val :=
    funext fun i => hz _ i.property
  rw [slope,slope,he]

set_option synthInstance.maxHeartbeats 100000 in
theorem response_central (x z : Site → P.menu.A) :
    D.response x u h 0 z = fderiv ℝ D.gain u h * D.slope u (x 0) z := by
  let y : Response.Block.Table n P.menu.A := fun k => z k.val
  let F := fun t => (D.rule.block n t P.menu.mark y).mass (x 0)
  have hd := ((Lift.block_differentiable (i := D.slot) n (D.gain u) (x 0) y).hasDerivAt.log
    ((D.rule.block n (D.gain u) P.menu.mark y).positive _).ne').comp_hasFDerivAt u
      (D.analytic u).differentiableAt.hasFDerivAt
  have he : (fun k => z (Formula.offset n 0 k).val) = y := by
    funext k
    change z (k.val + n • (0:Site)) = z k.val
    rw [smul_zero,add_zero]
  rw [response,he]
  change fderiv ℝ ((fun t => Real.log (((P.menu.rule D.slot).block n t P.menu.mark y).mass (x 0))) ∘ D.gain) u h =
    fderiv ℝ D.gain u h * (deriv F (D.gain u) / F (D.gain u))
  rw [hd.fderiv,smul_apply,smul_eq_mul]
  exact mul_comm _ _

def gainReading (x : Site → P.menu.A) : ℝ := D.reverse u (D.slope u (x 0)) x

theorem reverse_response (hu : u ∈ D.inputs) :
    (fun x => D.reverse u (D.response x u h 0) x) =
      (fderiv ℝ D.gain u h) • D.gainReading u := by
  have : Nonempty P.menu.A := ⟨a⟩
  funext x
  obtain ⟨_,hf⟩ := (D.response_reads x u h 0).boxBound w
  obtain ⟨_,hg⟩ := (D.slope_reads u (x 0)).boxBound w
  refine tendsto_nhds_unique (D.expect_limit x hu hf) ?_
  refine ((D.expect_limit x hu hg).const_mul (fderiv ℝ D.gain u h)).congr fun j => ?_
  simp only [expect,D.response_central,Law.mean_const_mul]

set_option synthInstance.maxHeartbeats 100000 in
def correction : Space P.menu.A →L[ℝ] Space P.menu.A :=
  (fderiv ℝ D.gain u).smulRight (Projection.bracket w a (D.gainReading u))

set_option synthInstance.maxHeartbeats 100000 in
def fixedPart : Space P.menu.A →L[ℝ] Space P.menu.A :=
  D.derivativeLimit u - D.correction u

set_option synthInstance.maxHeartbeats 100000 in
theorem correction_apply {r C : ℝ} (hu : u ∈ D.inputs)
    (hd : Projection.Decay r C (fun x => D.reverse u (D.response x u h 0) x))
    (hr : w.value^2*r < 1) :
    D.correction u h =
      Projection.bracket w a (fun x => D.reverse u (D.response x u h 0) x) := by
  rw [correction,ContinuousLinearMap.smulRight_apply]
  by_cases he : fderiv ℝ D.gain u h = 0
  · have ht := D.reverse_response u h hu
    rw [he,zero_smul] at ht
    rw [he,zero_smul,ht]
    have hz := hd.bracket_smul hr a 0
    rw [zero_smul,zero_smul] at hz
    exact hz.symm
  have ht := hd.bracket_smul hr a (fderiv ℝ D.gain u h)⁻¹
  rw [D.reverse_response u h hu,inv_smul_smul₀ he] at ht
  rw [ht,smul_inv_smul₀ he,D.reverse_response u h hu]

end UniqueCFT.Report.Radial.Step
end
