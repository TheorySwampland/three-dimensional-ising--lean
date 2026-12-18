module

public import StressTensor.Separation.Basic
public import StressTensor.Route.Basic
public import UniqueCFT.Conformal.Radial.Cubic
public import UniqueCFT.Field.Ordered.Definition

/-! Folded magnetic test functions on the continuum. The fourth row of
the character table has the same negative sign as the lattice channel. -/

@[expose] public section
noncomputable section
namespace StressTensor.Cone

open QFTInfra.Foundation QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open UniqueCFT.Radial StressTensor.Separation

/-- Tests used to read the four individual copies. -/
def image (g : Fin 4) (f : RealTest) : RealTest :=
  ![f, (mirror (axis 0)).pull f, (mirror (axis 1)).pull f,
    (mirror (axis 0)).pull ((mirror (axis 1)).pull f)] g

theorem image_apply (g : Fin 4) (f : RealTest) (x : Point 2) :
    image g f x = f (act g x) := by
  fin_cases g
  · change f x = f (act 0 x)
    rw [act_zero]
  · change (mirror (axis 0)).pull f x = f (act 1 x)
    rw [UniqueCFT.Coupling.Rigid.pull_apply]
    apply congrArg f
    funext i
    rw [mirror_axis]
    fin_cases i <;> norm_num [act]
  · change (mirror (axis 1)).pull f x = f (act 2 x)
    rw [UniqueCFT.Coupling.Rigid.pull_apply]
    apply congrArg f
    funext i
    rw [mirror_axis]
    fin_cases i <;> norm_num [act]
  · change (mirror (axis 0)).pull ((mirror (axis 1)).pull f) x = f (act 3 x)
    rw [UniqueCFT.Coupling.Rigid.pull_apply,UniqueCFT.Coupling.Rigid.pull_apply]
    apply congrArg f
    funext i
    rw [mirror_axis,mirror_axis]
    fin_cases i <;> norm_num [act]

theorem image_compact (g : Fin 4) {f : RealTest} (hf : HasCompactSupport ⇑f) :
    HasCompactSupport ⇑(image g f) := by
  fin_cases g
  · exact hf
  · exact (mirror (axis 0)).pull_compact hf
  · exact (mirror (axis 1)).pull_compact hf
  · exact (mirror (axis 0)).pull_compact ((mirror (axis 1)).pull_compact hf)

theorem image_op (g a : Fin 4) (f : RealTest) :
    image a (image g f) = image (op g a) f := by
  ext x
  rw [image_apply,image_apply,image_apply,act_op]

@[simp] theorem image_zero (f : RealTest) : image 0 f = f := rfl

def weight (c g : Fin 4) : ℝ :=
  !![1/4, 1/4, 1/4, 1/4;
     1/4,-1/4, 1/4,-1/4;
     1/4, 1/4,-1/4,-1/4;
    -1/4, 1/4, 1/4,-1/4] c g

theorem channel_eq (c : Fin 4) (v : Fin 4 → ℝ) :
    ∑ g, weight c g * v g = Route.channel (v 0) (v 1) (v 2) (v 3) c := by
  fin_cases c <;> norm_num [weight,Route.channel,Fin.sum_univ_succ] <;> ring

def test (c : Fin 4) (f : RealTest) : RealTest := ∑ g, weight c g • image g f

def reading (c : Fin 4) (f : RealTest) (ω : TemperedField) : ℝ := ω (test c f)

theorem reading_eq (c : Fin 4) (f : RealTest) (ω : TemperedField) :
    reading c f ω = Route.channel (ω f) (ω (image 1 f)) (ω (image 2 f)) (ω (image 3 f)) c := by
  simp only [reading,test,map_sum,map_smul,smul_eq_mul]
  exact channel_eq c (fun g => ω (image g f))

theorem test_apply (c : Fin 4) (f : RealTest) (x : Point 2) :
    test c f x = ∑ g, weight c g * f (act g x) := by
  simp only [test,sum_apply,smul_apply,smul_eq_mul,image_apply]

@[simp] theorem reading_neg (c : Fin 4) (f : RealTest) (ω : TemperedField) :
    reading c f (-ω) = -reading c f ω := rfl

/-- A nonnegative compact test entirely inside the open positive chamber. -/
structure Probe (f : RealTest) : Prop where
  compact : HasCompactSupport ⇑f
  nonneg : ∀ x, 0 ≤ f x
  chamber : ∀ x ∈ tsupport ⇑f, Chamber x

/-- A product of folded readings, permitting repetitions and an empty list. -/
def word {n : ℕ} (c : Fin n → Fin 4) (f : Fin n → RealTest) (ω : TemperedField) : ℝ :=
  ∏ i, reading (c i) (f i) ω

theorem word_memLp {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    (hμ : IsSubsequentialScalingLimit ν p a μ) {n : ℕ}
    (c : Fin n → Fin 4) (f : Fin n → RealTest) :
    MeasureTheory.MemLp (word c f) 2 μ.toMeasure :=
  UniqueCFT.field_product_memLp hμ (fun i => test (c i) (f i))

end StressTensor.Cone
end
