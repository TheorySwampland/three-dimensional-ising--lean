module

public import UniqueCFT.Lattice.Report.Arc.Operator
public import UniqueCFT.Lattice.Report.Arc.BalanceLimit
public import UniqueCFT.Lattice.Report.Arc.Separation.Connected
public import UniqueCFT.Lattice.Report.Arc.Represented

/-! Lowering the coefficient ring commutes with the infinite reverse
operator. The finite and infinite spatial bounds follow from the
same solved posterior and its regular source energy. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Arc

open QFTModel.Ising3D Null Radial
open scoped TensorProduct Classical

variable {A B : Type} [CommRing A] [Algebra ℝ A] [CommRing B] [Algebra ℝ B]
    {Y : Type} [Fintype Y] {n : ℕ} {b : Base A} {c : Base B}
    [FiniteDimensional ℝ A] [FiniteDimensional ℝ B]

namespace Posterior

open Filter
open scoped Topology

variable {w : Weight} {a : Y} {q : A ⊗[ℝ] Space Y} {T : Reading b n Y}
    {D : Differential A B} {V : Local B Y}

omit [FiniteDimensional ℝ A] [FiniteDimensional ℝ B] in
theorem Solved.project (h : Solved w a q T) (c : Base B) (π : A →ₐ[ℝ] B) :
    Solved w a (π.toLinearMap.rTensor _ q) (T.project c π) := by
  obtain ⟨M,hM,hs⟩ := h
  refine ⟨M,hM,fun l => ?_⟩
  have he : row w a (π.toLinearMap.rTensor _ q) (T.project c π) l =
      row w a q T (l.comp π.toLinearMap) := by
    funext j x e
    refine LinearMap.ext fun f => ?_
    simp only [row_expect,LinearMap.comp_apply,AlgHom.toLinearMap_apply,project_expect c π,
      AlgHom.commutes]
  rw [he]
  exact hs _

theorem Solved.project_reverse (h : Solved w a q T) (c : Base B) (π : A →ₐ[ℝ] B)
    (F : Local A Y) :
    π.toLinearMap.rTensor _ (reverse w a q T F) =
      reverse w a (π.toLinearMap.rTensor _ q) (T.project c π) (π.toLinearMap.rTensor _ F) := by
  apply eval_ext
  intro x
  rw [Differential.eval_tensor]
  let q₀ := π.toLinearMap.rTensor _ q
  let T₀ := T.project c π
  have ht : RowLimit (fun j => expect w a q₀ T₀ j x x
      (fun y => eval y (π.toLinearMap.rTensor _ F)))
      (π (eval x (reverse w a q T F))) := by
    intro l
    refine (h.limit F x x (l.comp π.toLinearMap)).congr fun j => ?_
    simp only [LinearMap.comp_apply,AlgHom.toLinearMap_apply,project_expect c π,
      Differential.eval_tensor]
    rfl
  exact ht.unique ((h.project c π).limit _ x x)

theorem Solved.lower_reverse (h : Solved w a q T) (c : Base B) (D : Differential A B) :
    D.lowerMap (reverse w a q T) =
      reverse w a (D.project.toLinearMap.rTensor _ q) (T.project c D.project) := by
  apply LinearMap.ext
  intro F
  induction F using TensorProduct.inductionOn with
  | tmul u f =>
    rw [D.lowerMap_tmul,h.project_reverse c D.project,LinearMap.rTensor_tmul,
      AlgHom.toLinearMap_apply,map_one,←map_smul,TensorProduct.smul_tmul',smul_eq_mul,mul_one]
  | add x y hx hy => rw [map_add,hx,hy,map_add]

theorem Solved.control (h : Solved w a q T)
    (hr : Resampling.RegularEnergy w a q) (ho : Odd n) : PairControl w a q T :=
  fun J V x e l => Separation.summable_control (Separation.finite_pair h hr ho J V x e l)

theorem Solved.balance_limit (h : Solved w a q T) (c : Base B)
    (hr : Resampling.RegularEnergy w a q) (ho : Odd n)
    (hV : Ratio w a V (D.dot.rTensor _ q)) (F : Local A Y)
    (χ : ℕ → Site →₀ ℝ) (ζ : ℕ → Site → Site →₀ ℝ)
    (hχ : TendsOne χ) (hζ : ∀ s ∈ Seam.cell n 0, TendsOne (fun j => ζ j s))
    (l : B →ₗ[ℝ] ℝ) (p : ℕ) :
    let J := D.project.toLinearMap.rTensor _ F
    let R := D.lowerMap (reverse w a q T)
    let U := D.insertion c T R
    Tendsto (fun j => gauge p (coefficient l
      (D.dotMap (reverse w a q T) J -
        balance n R U V (U 0 (unit B Y)) J (χ j) (ζ j)))) atTop (𝓝 0) := by
  have h₀ := h.project c D.project
  have hr' := regularEnergy_push hr D.project.toLinearMap
  have hh := Posterior.balance_limit ho.pos h h₀ (h₀.control hr' ho) hr' ho hV F χ ζ hχ hζ l p
  dsimp only at hh ⊢
  simp only [D.dot_apply,←h.lower_reverse c D,add_sub_cancel_right] at hh
  exact hh

end Posterior

end UniqueCFT.Report.Arc
end
