module

public import UniqueCFT.Lattice.Report.Null.Translate
public import UniqueCFT.Lattice.Report.Null.TableParity
public import UniqueCFT.Lattice.Report.Projection.Bracket

/-! Coordinate differences on the full finite-algebra-valued space
of rapidly localized readings. A vanishing bracket is tested in
each real component with its original exponential convergence bound. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Arc

open QFTModel.Ising3D Null Radial
open scoped TensorProduct Classical

def axis (i : Fin 3) : Site := Pi.single i 1

def one (Y : Type) : ↥(localized Y) :=
  ⟨fun _ => 1,localized_iff.mpr fun _ => ⟨1,zero_le_one,fun _ => by simp,fun _ _ _ _ => by simp⟩⟩

variable {B Y : Type} [CommRing B] [Algebra ℝ B]

def unit (B Y : Type) [CommRing B] [Algebra ℝ B] : B ⊗[ℝ] ↥(localized Y) :=
  (1:B) ⊗ₜ[ℝ] one Y

@[simp] theorem eval_unit (x : Site → Y) : eval x (unit B Y) = 1 := by
  rw [unit,eval_tmul]
  exact one_smul ℝ _

def delta (i : Fin 3) (X : B ⊗[ℝ] ↥(localized Y)) :=
  shiftA B Y (axis i) X - X

def divergence (Z : Fin 3 → B ⊗[ℝ] ↥(localized Y)) := ∑ i, delta i (Z i)

def BracketZero [Fintype Y] (w : Weight) (a : Y) (W : B ⊗[ℝ] ↥(localized Y)) : Prop :=
  ∀ l : B →ₗ[ℝ] ℝ, ∃ r C : ℝ, w.value^2*r < 1 ∧
    Projection.Decay r C (coefficient l W).val ∧
    Projection.bracket w a (coefficient l W).val = 0

theorem shift_tmul (i : Site) (b : B) (f : ↥(localized Y)) :
    shiftA B Y i (b ⊗ₜ[ℝ] f) = b ⊗ₜ[ℝ] shiftMap Y i f := by
  rw [shiftA,LinearMap.baseChange_tmul]

@[simp] theorem shift_unit (i : Site) : shiftA B Y i (unit B Y) = unit B Y := by
  rw [unit,shift_tmul]
  rfl

theorem shift_shift (i j : Site) (X : B ⊗[ℝ] ↥(localized Y)) :
    shiftA B Y i (shiftA B Y j X) = shiftA B Y (i+j) X := by
  induction X using TensorProduct.inductionOn with
  | tmul b f =>
    rw [shift_tmul,shift_tmul,shift_tmul]
    congr 1
    apply Subtype.ext
    funext x
    exact congrArg f.val (funext fun k => congrArg x (add_assoc i j k).symm)
  | add X Y hx hy => rw [map_add,map_add,hx,hy,map_add]

@[simp] theorem shift_zero (X : B ⊗[ℝ] ↥(localized Y)) : shiftA B Y 0 X = X := by
  induction X using TensorProduct.inductionOn with
  | tmul b f =>
    rw [shift_tmul]
    congr 1
    apply Subtype.ext
    funext x
    exact congrArg f.val (funext fun k => congrArg x (zero_add k))
  | add X Y hx hy => rw [map_add,hx,hy]

end UniqueCFT.Report.Arc
end
