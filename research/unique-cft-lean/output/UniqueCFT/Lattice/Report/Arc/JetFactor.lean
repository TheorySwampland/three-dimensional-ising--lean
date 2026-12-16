module

public import UniqueCFT.Analysis.Rigidity.Arc.RealForm
public import UniqueCFT.Lattice.Report.Null.Ring

/-! An arc out of a finite local real algebra automatically has
real constant term. The nilpotent part of a coefficient maps to
the kernel of the complex residue. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Arc.RealJet

open Report.Null (Base)

variable {A : Type} [CommRing A] [Algebra ℝ A] {n : ℕ}
    (b : Base A) (f : A →ₐ[ℝ] Jet ℂ n)

theorem mapped_constant (x : A) : Jet.constant ℂ n (f x) = (b.residue x : ℂ) := by
  let y := x - algebraMap ℝ A (b.residue x)
  have hy : y ∈ b.ideal := show b.residue y = 0 by
    unfold y
    rw [map_sub,AlgHom.commutes,Algebra.algebraMap_self_apply,sub_self]
  have hp := Ideal.pow_mem_pow hy b.order
  rw [Base.ideal,b.nil,Submodule.mem_bot] at hp
  have hh : (Jet.constant ℂ n (f y))^b.order = 0 := by
    rw [←map_pow,←map_pow,hp,map_zero,map_zero]
  have hz := eq_zero_of_pow_eq_zero hh
  unfold y at hz
  rw [map_sub,AlgHom.commutes,map_sub,IsScalarTower.algebraMap_apply ℝ ℂ,
    (Jet.constant ℂ n).commutes] at hz
  exact sub_eq_zero.mp hz

def factor : A →ₐ[ℝ] RealJet n :=
  f.codRestrict (realForm n) fun x => by
    change (Jet.constant ℂ n (f x)).im = 0
    rw [mapped_constant b f,Complex.ofReal_im]

@[simp] theorem factor_val (x : A) : (factor b f x).val = f x := rfl

theorem factor_residue (x : A) : residue n (factor b f x) = b.residue x := by
  change (Jet.constant ℂ n (f x)).re = _
  rw [mapped_constant b f,Complex.ofReal_re]

theorem factor_unique (g : A →ₐ[ℝ] RealJet n) (hg : ∀ x, (g x).val = f x) :
    g = factor b f := AlgHom.ext fun x => Subtype.ext (hg x)

theorem factor_zero (x : A) : factor b f x = 0 ↔ f x = 0 :=
  ⟨fun h => congrArg Subtype.val h,fun h => Subtype.ext h⟩

theorem factor_project (g : A →ₐ[ℝ] Jet ℂ (n+1)) :
    (project n).comp (factor b g) =
      factor b (((Jet.project n).restrictScalars ℝ).comp g) := by
  exact factor_unique _ _ _ fun _ => rfl

end UniqueCFT.Rigidity.Arc.RealJet
end
