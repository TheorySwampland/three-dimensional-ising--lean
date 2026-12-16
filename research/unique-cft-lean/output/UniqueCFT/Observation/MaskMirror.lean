module

public import UniqueCFT.Observation.MaskParameterGrid

/-! Spatial conjugation of the corrected special map. A local chart with
parameter r b is the centered physical map with parameter b. Reflection
in the central plane then exchanges the two signed charts exactly. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation.Tiling

open QFTInfra.Foundation QFTModel.Ising3D.QuantumFieldTheory

/-- The linear part of the mirror in the coordinate plane. -/
def flipAxis (a : Fin 3) (x : Space) : Space := fun i => if i = a then -x i else x i

/-- A special map in physical coordinates, centered at z. -/
def centeredMap (z b x : Space) : Space := z + specialMap b (x - z)

/-- Its inverse length factor. -/
def centeredDenom (z b x : Space) : ℝ := specialDenom b (x - z)

theorem flipAxis_dot (a : Fin 3) (x y : Space) : flipAxis a x ⬝ᵥ flipAxis a y = x ⬝ᵥ y := by
  apply Finset.sum_congr rfl
  intro i _
  unfold flipAxis
  split <;> simp

@[simp] theorem sqLength_flipAxis (a : Fin 3) (x : Space) :
    sqLength (flipAxis a x) = sqLength x := flipAxis_dot a x x

@[simp] theorem flipAxis_smul (a : Fin 3) (r : ℝ) (x : Space) :
    flipAxis a (r • x) = r • flipAxis a x := by
  funext i
  simp only [flipAxis, Pi.smul_apply, smul_eq_mul]
  split <;> simp

@[simp] theorem flipAxis_neg (a : Fin 3) (x : Space) :
    flipAxis a (-x) = -flipAxis a x := by
  funext i
  simp only [flipAxis, Pi.neg_apply]
  split <;> rfl

theorem flipAxis_sub (a : Fin 3) (x y : Space) :
    flipAxis a (x - y) = flipAxis a x - flipAxis a y := by
  funext i
  simp only [flipAxis, Pi.sub_apply]
  split <;> ring

theorem flipAxis_parameter (a : Fin 3) (h : ℝ) :
    flipAxis a (h • Pi.single a (1 : ℝ)) = -(h • Pi.single a (1 : ℝ)) := by
  funext i
  by_cases hi : i = a <;> simp [flipAxis, hi]

theorem specialDenom_flipAxis (a : Fin 3) (b x : Space) :
    specialDenom (flipAxis a b) (flipAxis a x) = specialDenom b x := by
  rw [specialDenom, flipAxis_dot, sqLength_flipAxis, sqLength_flipAxis, specialDenom]

theorem specialMap_flipAxis (a : Fin 3) (b x : Space) :
    specialMap (flipAxis a b) (flipAxis a x) = flipAxis a (specialMap b x) := by
  rw [specialMap, specialDenom_flipAxis, sqLength_flipAxis, specialMap, flipAxis_smul,
    flipAxis_sub, flipAxis_smul]

theorem reflect_eq (a : Fin 3) (r : ℝ) (z : Index) (x : Space) :
    reflect a r z x = center r z + flipAxis a (x - center r z) := by
  funext i
  simp only [reflect, flipAxis, Pi.add_apply, Pi.sub_apply]
  split <;> ring

/-- Scaling a centered physical chart produces the linearized local
parameter. The identity also holds wherever a denominator vanishes,
with the field convention for inverse zero. -/
theorem centeredDenom_scale (z b x : Space) (r : ℝ) :
    centeredDenom z b (z + r • x) = specialDenom (r • b) x := by
  rw [centeredDenom, add_sub_cancel_left, specialDenom, specialDenom, sqLength_smul,
    sqLength_smul, dotProduct_smul, smul_dotProduct]
  simp only [smul_eq_mul]
  ring

theorem centeredMap_scale (z b x : Space) (r : ℝ) :
    centeredMap z b (z + r • x) = z + r • specialMap (r • b) x := by
  unfold centeredMap
  rw [specialMap, show specialDenom b (z + r • x - z) = _ from centeredDenom_scale z b x r,
    add_sub_cancel_left, sqLength_smul, specialMap]
  funext i
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

variable {a : Fin 3} {b : Space}

theorem centeredDenom_reflect (hb : flipAxis a b = -b) (r : ℝ) (z : Index) (x : Space) :
    centeredDenom (center r z) b (reflect a r z x) = centeredDenom (center r z) (-b) x := by
  have he : flipAxis a (-b) = b := by rw [flipAxis_neg, hb, neg_neg]
  rw [centeredDenom, reflect_eq, add_sub_cancel_left]
  exact (congrArg (fun v => specialDenom v (flipAxis a (x - center r z))) he.symm).trans
    (specialDenom_flipAxis a (-b) (x - center r z))

theorem centeredMap_reflect (hb : flipAxis a b = -b) (r : ℝ) (z : Index) (x : Space) :
    centeredMap (center r z) b (reflect a r z x) =
      reflect a r z (centeredMap (center r z) (-b) x) := by
  have he : flipAxis a (-b) = b := by rw [flipAxis_neg, hb, neg_neg]
  rw [centeredMap, reflect_eq, add_sub_cancel_left, reflect_eq, centeredMap, add_sub_cancel_left,
    ← specialMap_flipAxis, he]

end UniqueCFT.Observation.Tiling
end
