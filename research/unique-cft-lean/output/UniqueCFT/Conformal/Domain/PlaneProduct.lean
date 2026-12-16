module

public import UniqueCFT.Entropy.Planar.Multiplier
public import UniqueCFT.Conformal.Domain.SpatialGNS

/-! Algebraic realization of unbounded multiplication on the plane.
The graph formula is used whenever the product belongs to L². The
extension in the test parameter simply supplies a total linear map,
including at pairs never evaluated by a domain theorem. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Diamond.Domain.Magnetic.Plane

open MeasureTheory Filter Entropy.Planar
open QFTModel.Ising3D
open scoped InnerProductSpace

variable {Ω : Type*} {m : MeasurableSpace Ω} [m₀ : MeasurableSpace Ω] {μ : Measure Ω}

/-- The multiplication graph for a real reading of the initial plane. -/
def Product (f : Lp ℝ 2 μ) (x y : Space m μ) : Prop :=
  y.val =ᵐ[μ] fun ω => f ω • x.val ω

variable {x y z : Space m μ} {f g : Lp ℝ 2 μ}

theorem Product.unique (hy : Product f x y) (hz : Product f x z) : y = z :=
  eq_of_ae (hy.trans hz.symm)

theorem Product.zero (x : Space m μ) : Product 0 x 0 := by
  filter_upwards [Lp.coeFn_zero ℂ 2 μ, Lp.coeFn_zero ℝ 2 μ] with ω h₁ h₂
  change ((0 : Lp ℂ 2 μ) : Ω → ℂ) ω = ((0 : Lp ℝ 2 μ) : Ω → ℝ) ω • x.val ω
  simp only [h₁, h₂, Pi.zero_apply, zero_smul]

theorem Product.add (hy : Product f x y) (hz : Product g x z) : Product (f+g) x (y+z) := by
  filter_upwards [hy, hz, Lp.coeFn_add f g, Lp.coeFn_add y.val z.val] with ω hy' hz' h₁ h₂
  change ((y.val + z.val : Lp ℂ 2 μ) : Ω → ℂ) ω = (f+g : Lp ℝ 2 μ) ω • x.val ω
  simp only [h₁,h₂,Pi.add_apply,hy',hz',add_smul]

theorem Product.smul (c : ℝ) (hy : Product f x y) : Product (c • f) x (c • y) := by
  filter_upwards [hy, Lp.coeFn_smul c f, Lp.coeFn_smul c y.val] with ω h h₁ h₂
  change ((c • y.val : Lp ℂ 2 μ) : Ω → ℂ) ω = (c • f : Lp ℝ 2 μ) ω • x.val ω
  simp only [h₁,h₂,Pi.smul_apply,h,smul_smul,smul_eq_mul]

theorem Product.symmetric {w : Space m μ} (hx : Product f x y) (hz : Product f z w) :
    ⟪y,z⟫_ℂ = ⟪x,w⟫_ℂ := by
  change ⟪y.val,z.val⟫_ℂ = ⟪x.val,w.val⟫_ℂ
  rw [MeasureTheory.L2.inner_def, MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hx, hz] with ω hx' hz'
  rw [hx', hz']
  change ⟪f ω • x.val ω,z.val ω⟫_ℂ = ⟪x.val ω,f ω • z.val ω⟫_ℂ
  rw [Complex.real_smul, Complex.real_smul,
    RCLike.inner_apply, RCLike.inner_apply, map_mul, Complex.conj_ofReal]
  ring

def admissible (x : Space m μ) : Submodule ℝ (Lp ℝ 2 μ) where
  carrier := {f | ∃ y, Product f x y}
  zero_mem' := ⟨0,Product.zero x⟩
  add_mem' := by
    rintro _ _ ⟨y,hy⟩ ⟨z,hz⟩
    exact ⟨_,hy.add hz⟩
  smul_mem' := by
    rintro c _ ⟨y,hy⟩
    exact ⟨_,hy.smul c⟩

def partialProduct (x : Space m μ) : admissible x →ₗ[ℝ] Space m μ where
  toFun f := (show ∃ y, Product f.val x y from f.property).choose
  map_add' f g := Product.unique
    (show ∃ y, Product (f+g).val x y from (f+g).property).choose_spec
    ((show ∃ y, Product f.val x y from f.property).choose_spec.add
      (show ∃ y, Product g.val x y from g.property).choose_spec)
  map_smul' c f := Product.unique
    (show ∃ y, Product (c • f).val x y from (c • f).property).choose_spec
    ((show ∃ y, Product f.val x y from f.property).choose_spec.smul c)

def multiply (x : Space m μ) : Lp ℝ 2 μ →ₗ[ℝ] Space m μ :=
  (partialProduct x).exists_extend.choose

theorem Product.multiply_eq (h : Product f x y) : multiply x f = y := by
  let p : admissible x := ⟨f, y, h⟩
  have he := DFunLike.congr_fun (partialProduct x).exists_extend.choose_spec p
  change multiply x f = partialProduct x p at he
  exact he.trans (Product.unique (show ∃ y, Product p.val x y from p.property).choose_spec h)

end UniqueCFT.Diamond.Domain.Magnetic.Plane
end
