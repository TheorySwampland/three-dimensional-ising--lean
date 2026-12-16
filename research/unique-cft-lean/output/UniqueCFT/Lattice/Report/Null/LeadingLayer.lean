module

public import UniqueCFT.Lattice.Report.Null.LeadingShift
import Mathlib.Tactic.Abel

/-! A readout intertwining a single residual spectral value vanishes
when it kills the real section. The reduced inverse raises the order
of vanishing by one at each step. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Null

variable {A E H K N : Type} [CommRing A] [Algebra ℝ A] [AddCommGroup E] [Module A E]
    [AddCommGroup H] [Module A H] [AddCommGroup K] [Module A K] [AddCommGroup N] [Module A N]
    {B : Base A} {D : Mode A E N K} {P : System B D}
    {Y : E →ₗ[A] H} {F : Module.End A H}

theorem System.erase_intertwiner (P : System B D)
    (hF : B.Small 1 (F-D.value • LinearMap.id))
    (hr : ∀ x, Y (P.R x) = F (Y x)) (hn : ∀ n, Y (P.σ n) = 0)
    (hu : ∀ y, Y (D.U y) = 0) : Y = 0 := by
  have low (j : ℕ) : B.Small j Y := by
    induction j with
    | zero =>
      intro x
      rw [Base.layer_zero]
      exact Submodule.mem_top
    | succ j ih =>
      intro x
      obtain ⟨n,hx⟩ := D.right x
      have h₁ := ih.push (P.near (D.G x))
      have h₂ := ih.push (P.lift n)
      have h₃ := hF.push (ih (D.G x))
      rw [add_comm 1 j] at h₁ h₂
      rw [LinearMap.sub_apply,map_sub,hr] at h₁
      rw [LinearMap.sub_apply,map_sub,hn,hx,map_sub,map_sub,map_sub,map_smul,hu,sub_zero] at h₂
      rw [LinearMap.sub_apply,LinearMap.smul_apply,LinearMap.id_apply] at h₃
      have he := (B.layer H (j+1)).add_mem h₂ ((B.layer H _).sub_mem h₃ h₁)
      convert he using 1
      abel
  exact (low B.order).order_eq_zero

include A in
private theorem double_zero {x : H} (h : x+x = 0) : x = 0 := by
  have hu : IsUnit (2:A) := by
    have hh := (isUnit_iff_ne_zero.mpr (by norm_num : (2:ℝ) ≠ 0)).map (algebraMap ℝ A)
    rw [show (2:ℝ) = 1+1 by norm_num,map_add,map_one,one_add_one_eq_two] at hh
    exact hh
  have hh : (2:A) • x = 0 := by rw [two_smul,h]
  have hz := congrArg ((↑hu.unit⁻¹ : A) • ·) hh
  rw [smul_smul,show (↑hu.unit⁻¹ : A) * 2 = 1 from hu.unit.inv_mul,one_smul,smul_zero] at hz
  exact hz

theorem erase_parity {S I : Module.End A E} {T J : Module.End A K}
    {U : K →ₗ[A] E} {k : ℕ}
    (hs : ∀ x, Y (S x) = Y x) (hi : ∀ x, Y (I x) = (-1:A)^k • Y x)
    (hsu : ∀ y, S (U y) = U (T y)) (hiu : ∀ y, I (U y) = U (J y))
    (hp : ∀ y, (1+(-1:A)^k • J : Module.End A K) ((1+T) y) = 0) (y : K) :
    Y (U y) = 0 := by
  have h₁ (z : K) : Y (U (T z)) = Y (U z) := by rw [← hsu,hs]
  have h₂ (z : K) : Y (U (J z)) = (-1:A)^k • Y (U z) := by rw [← hiu,hi]
  have he := congrArg (fun z => Y (U z)) (hp y)
  have hm : (-1:A)^k * (-1)^k = 1 := by rw [← mul_pow,neg_mul_neg,one_mul,one_pow]
  simp only [LinearMap.add_apply,LinearMap.smul_apply,one_apply_eq_self,map_add,map_smul,
    map_zero,h₁,h₂,smul_smul,hm,one_smul] at he
  exact double_zero (A := A) (double_zero (A := A) he)

end UniqueCFT.Report.Null
end
