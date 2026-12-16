module

public import UniqueCFT.Model.Report.JetDot
public import UniqueCFT.Model.Report.JetProjection
public import UniqueCFT.Lattice.Report.Arc.RatioMean
public import UniqueCFT.Lattice.Report.Arc.CubeEnergy

/-! A stationary tangent admits a rapid density with both actual
symmetries. Subtracting the scalar mean has no effect on its ratios
and does not require an invariant mean for the averaging step. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Radial.JetChart

open Null QFTModel.Ising3D Arc Spatial
open scoped TensorProduct Classical

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {n : ℕ} {w : Weight} {a : P.menu.A}
    {D : Step P n w a} {Z : BlockMap P n w a D.slot D.parameter}
    {q₀ : Space P.menu.A} (M : JetChart D Z q₀)
    {A B : Type} [CommRing A] [Algebra ℝ A] [FiniteDimensional ℝ A]
    [CommRing B] [Algebra ℝ B] [FiniteDimensional ℝ B]
    (b : Base A) (c : Base B) (H : Differential A B) (q : A ⊗[ℝ] M.E)
    (hq : coefficient b.residue.toLinearMap q = M.x)
    (hu : q₀ ∈ D.inputs) (hc : Resampling.RegularEnergy w a (M.embedArc q))
    (ho : Odd n) (hr : M.rotate.toLinearMap.baseChange A q = q)
    (hf : taylorValue b q M.R = q)
    (G : MenuAction Cube.action P.menu)
    (hg : ∀ g, (Cube.action.relabel G.act g).SymmetricRing w (M.embedArc q))
    (ℓ : Local B P.menu.A →ₗ[B] B)
    (hℓ : ℓ (unit B P.menu.A) = 1)

set_option synthInstance.maxHeartbeats 120000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1000000

include hq hu hc ho hr hf hg hℓ c

theorem arc_scalar :
    ∃ V : Local B P.menu.A, Ratio w a V (H.dot.rTensor _ (M.embedArc q)) ∧
      V = (tableSpin P.menu.flip).baseChange B V ∧
      (∀ g, V = (Cube.action.reading G.act g).baseChange B V) ∧ ℓ V = 0 := by
  have hs : (Relabel.spin P.menu.flip P.menu.involutive).SymmetricRing w
      (H.dot.rTensor _ (M.embedArc q)) := by
    intro l
    rw [coefficient_apply]
    exact M.spin_of_rotated q hr _
  have hG : ∀ g, (Cube.action.relabel G.act g).SymmetricRing w
      (H.dot.rTensor _ (M.embedArc q)) := by
    intro g l
    rw [coefficient_apply]
    exact hg _ _
  obtain ⟨U,hU⟩ := M.arc_ratio b c H q hq hu hc ho hr hf
  obtain ⟨W,hW,hp,hg'⟩ := hU.average G hs hG
  refine ⟨W - ℓ W • unit B P.menu.A,?_,?_,?_,?_⟩
  · intro l x
    refine (hW l x).congr_fun fun i => ?_
    change Wide.column a x l (W - ℓ W • unit B P.menu.A) i = Wide.column a x l W i
    simp only [Wide.column_eq,map_sub,map_smul,shift_unit,eval_unit,sub_sub_sub_cancel_right]
  · rw [map_sub,←hp,map_smul,spin_unit]
  · intro g
    have he : (Cube.action.reading G.act g).baseChange B (unit B P.menu.A) = unit B P.menu.A := by
      rw [unit,LinearMap.baseChange_tmul]
      rfl
    rw [map_sub,←hg' g,map_smul,he]
  rw [map_sub,map_smul ℓ (ℓ W) (unit B P.menu.A),hℓ,smul_eq_mul,mul_one,sub_self]

end UniqueCFT.Report.Radial.JetChart
end
