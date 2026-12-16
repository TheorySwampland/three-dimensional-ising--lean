module

public import UniqueCFT.Conformal.Modular.Inclusion.PathAxis
public import UniqueCFT.Conformal.Modular.Inclusion.Cut

/-! Positive-energy continuations of the nonnegative profile shifts and
of the physical null translation in the ordinary wedge. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Modular.Inclusion.Kinematics

open Geometry.Wedge Diamond.Domain

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {G : Ground E} (K : Kinematics G) {f : Profile}

def positiveAxis (K : Kinematics G) (ha : Allowed f) (hf : 0 ≤ f) : TubeAxis E :=
  pathAxis G.base (G.standardCut ha) (G.net.cut_anti hf) (K.positive_half hf) (K.route ha).path

theorem positiveAxis_real (ha : Allowed f) (hf : 0 ≤ f) (t : ℝ) (x : E) :
    (K.positiveAxis ha hf).act t x = K.system.flow f t x :=
  pathAxis_real G.base (G.standardCut ha) (G.net.cut_anti hf) (K.positive_half hf)
    (K.route ha).path t x

def verticalAxis (K : Kinematics G) : TubeAxis E :=
  K.positiveAxis (Allowed.const 1) (fun _ => zero_le_one)

theorem verticalAxis_real (t : ℝ) (x : E) :
    K.verticalAxis.act t x = K.system.weyl.vertical t x := by
  have he := K.positiveAxis_real (Allowed.const 1) (fun _ => zero_le_one) t x
  change _ = K.profile (const 1) t x at he
  rw [((K.route (Allowed.const 1)).path.unique (K.vertical_path 1))] at he
  simpa only [Flow.scale, one_mul] using! he

end UniqueCFT.Modular.Inclusion.Kinematics
end
