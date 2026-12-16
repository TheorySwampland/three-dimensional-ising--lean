module

public import UniqueCFT.Lattice.Report.Arc.Stationary
public import UniqueCFT.Lattice.Report.Arc.Balance
public import UniqueCFT.Lattice.Report.Arc.PosteriorLayer
public import UniqueCFT.Lattice.Report.Arc.PosteriorResidue
import Mathlib.Tactic.Abel

/-! Descending through the nilpotent layers upgrades uniqueness of
stationary scalar functionals to uniqueness of all stationary real
linear outputs on the full finite algebra. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Arc

open QFTModel.Ising3D Null Radial
open scoped TensorProduct Classical

variable {A B : Type} [CommRing A] [Algebra ℝ A] [CommRing B] [Algebra ℝ B]
    {Y : Type} [FiniteDimensional ℝ A]

open TensorProduct

def ScalarContinuous (M : Local A Y →ₗ[ℝ] ℝ) : Prop :=
  let _ := localTopology Y
  ∀ c : A, Continuous (fun f : ↥(localized Y) => M (c ⊗ₜ[ℝ] f))

def UniqueStationary (R : Module.End A (Local A Y)) : Prop :=
  ∀ M : Local A Y →ₗ[ℝ] ℝ, ScalarContinuous M → (∀ F, M (R F) = M F) →
    (∀ c : A, M (c ⊗ₜ[ℝ] one Y) = 0) → M = 0

variable {b : Base A} {M : Local A Y →ₗ[ℝ] ℝ}

omit [FiniteDimensional ℝ A] in
theorem layer_scalar {k : ℕ} {c : A} (hc : c ∈ b.ideal^k)
    (hi : ∀ d ∈ b.ideal^(k+1), ∀ f : ↥(localized Y), M (d ⊗ₜ[ℝ] f) = 0)
    (F : Local A Y) :
    M (c • F) = M (c ⊗ₜ[ℝ] coefficient b.residue.toLinearMap F) := by
  induction F using TensorProduct.inductionOn with
  | tmul d f =>
    have hz := hi (c*Posterior.center b d) (by
      rw [pow_succ]
      exact Ideal.mul_mem_mul hc (Posterior.center_nil b d)) f
    rw [Posterior.center,mul_sub,mul_smul_comm,mul_one,sub_tmul,smul_tmul,
      map_sub,sub_eq_zero] at hz
    rw [smul_tmul',smul_eq_mul,coefficient_tmul]
    exact hz
  | add x y hx hy => rw [smul_add,map_add,hx,hy,map_add,tmul_add,map_add]

omit [FiniteDimensional ℝ A] in
theorem unique_of_residue [Fintype Y] {w : Weight}
    (b : Base A) (a : Y) {U : Module.End ℝ ↥(localized Y)}
    {R : Module.End A (Local A Y)} (hu : HalfContract w U)
    (hr : ∀ f, coefficient b.residue.toLinearMap (R ((1:A) ⊗ₜ[ℝ] f)) = U f) :
    UniqueStationary R := by
  intro M hm he hz
  have step (k : ℕ) (hi : ∀ d ∈ b.ideal^(k+1), ∀ f : ↥(localized Y), M (d ⊗ₜ[ℝ] f) = 0) :
      ∀ c ∈ b.ideal^k, ∀ f : ↥(localized Y), M (c ⊗ₜ[ℝ] f) = 0 := by
    intro c hc
    let L := M.comp (TensorProduct.mk ℝ A ↥(localized Y) c)
    have hL (f) : L (U f) = L f := by
      have h := layer_scalar hc hi (R ((1:A) ⊗ₜ[ℝ] f))
      rw [hr,←map_smul R,smul_tmul',smul_eq_mul,mul_one,he] at h
      exact h.symm
    have hM : L = 0 := stationary_real hu (hm c) hL (hz c) a
    exact fun f => LinearMap.congr_fun hM f
  have all (j : ℕ) : ∀ c ∈ b.ideal^(b.order-j), ∀ f : ↥(localized Y), M (c ⊗ₜ[ℝ] f) = 0 := by
    induction j with
    | zero =>
      intro c hc f
      rw [Nat.sub_zero,Base.ideal,b.nil,Ideal.mem_bot] at hc
      rw [hc,zero_tmul,map_zero]
    | succ j ih =>
      rcases lt_or_ge j b.order with hj|hj
      · apply step
        rw [show b.order-(j+1)+1=b.order-j by omega]
        exact ih
      rwa [show b.order-(j+1)=b.order-j by omega]
  apply LinearMap.ext
  intro F
  induction F using TensorProduct.inductionOn with
  | tmul c f =>
    exact all b.order c (by rw [Nat.sub_self,pow_zero,Ideal.one_eq_top]; exact Submodule.mem_top) f
  | add x y hx hy => rw [map_add,hx,hy,map_add]

theorem Posterior.Solved.unique {ν : CriticalState} {p : NormalizationTest}
    {P : Protocol ν p} {n : ℕ} {w : Weight} {a : P.menu.A} {D : Step P n w a}
    {q : A ⊗[ℝ] Space P.menu.A} {T : Reading b n P.menu.A}
    (h : Posterior.Solved w a q T) (hu : Resampling.realPart b q ∈ D.inputs)
    (ht : T.Matches D q) (ho : Odd n) {U : Module.End ℝ ↥(localized P.menu.A)}
    (hc : HalfContract w U) (he : ∀ f, (U f).val = D.reverse (Resampling.realPart b q) f.val) :
    UniqueStationary (Posterior.reverse w a q T) := by
  apply unique_of_residue b a hc
  intro f
  apply Subtype.ext
  rw [h.reverse_residue D hu ht ho,coefficient_tmul,AlgHom.toLinearMap_apply,map_one,one_smul,he]

end UniqueCFT.Report.Arc
end
