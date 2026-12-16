module

public import UniqueCFT.Entropy.Kosaki.Double

/-! A finite two-copy realization of all three moments in the optimal
test. The auxiliary distribution and local reference are arbitrary on
null events as long as they cover the support of the physical law. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Kosaki

open Matrix ContinuousLinearMap Mutual
open scoped RealInnerProductSpace

variable {U V B C R : Type*}

/-- The records consist of an observed boundary B, spectator C, and
auxiliary variable R. The physical local alphabet is U × V. -/
structure TwoCopy
    (ρ : Matrix (U × V) (U × V) ℝ) (B C R : Type*) [Fintype B] [Fintype C] [Fintype R] where
  p : B × R → ℝ
  nonneg : ∀ ω, 0 ≤ p ω
  g : B → U × V → ℝ
  c : B → C → ℝ
  unit : ∀ b, ∑ j, c b j ^ 2 = 1
  D : B × R → U × V → ℝ
  copies : (B × C) ≃ (V × B × R) × (U × B × R)
  density : ρ = Fiber.density (Fiber.amplitude p g D)

namespace TwoCopy

open Fiber

variable [Fintype B] [Fintype C] [Fintype R] {ρ : Matrix (U × V) (U × V) ℝ}

/-- Factoring the square root of a joint probability table by a reference
law including a conditional auxiliary distribution. -/
def ofLaw (π : B × R → U × V → ℝ) (p : B × R → ℝ) (q : B → U × V → ℝ)
    (c : B → C → ℝ) (hp : ∀ ω, 0 ≤ p ω)
    (hc : ∀ b, ∑ j, c b j ^ 2 = 1)
    (hs : ∀ ω u, π ω u ≠ 0 → 0 < p ω * q ω.1 u)
    (e : (B × C) ≃ (V × B × R) × (U × B × R)) :
    TwoCopy (Fiber.density (fun ω u => Real.sqrt (π ω u))) B C R where
  p := p
  nonneg := hp
  g b u := Real.sqrt (q b u)
  c := c
  unit := hc
  D ω u := Real.sqrt (π ω u) / Real.sqrt (p ω * q ω.1 u)
  copies := e
  density := by
    apply congrArg Fiber.density
    funext ω u
    unfold amplitude
    by_cases hn : π ω u = 0
    · simp [hn]
    have hx := Real.sqrt_pos.mpr (hs ω u hn)
    rw [← mul_assoc, ← Real.sqrt_mul (hp ω), mul_div_cancel₀ _ hx.ne']

/-- The independent product-state vacuum. -/
def vacuum (M : TwoCopy ρ B C R) : FiberSpace (B × C) (U × V) :=
  vector (productAmplitude M.copies (amplitude M.p M.g M.D))

variable [Fintype U] [Fintype V] [DecidableEq B]

/-- Physical test vectors with the auxiliary record still visible. -/
def joint (M : TwoCopy ρ B C R) : B × R → FiberSpace (B × C) (U × V) :=
  recordVector M.g M.c M.D

theorem energy_joint (M : TwoCopy ρ B C R) : energy M.p M.joint = ρ.trace :=
  (energy_eq_trace M.nonneg M.g M.unit M.D).trans (congrArg Matrix.trace M.density.symm)

omit [DecidableEq B] in
theorem vacuum_unit (M : TwoCopy ρ B C R) (hr : ρ.trace = 1) : ‖M.vacuum‖ = 1 := by
  have he : ‖M.vacuum‖ ^ 2 = 1 := by
    unfold vacuum
    rw [← trace_density, product_density, ← M.density, trace_product hr]
  exact (sq_eq_one_iff.mp he).resolve_right fun h => (norm_nonneg _).not_gt
    (h.trans_lt (by norm_num))

/-- The second Gram vector is multiplication by the conditional product
moment on the observed boundary. -/
def conditionalVector {ι : Type*} (M : TwoCopy ρ B C R) (h : ι → R → ℝ)
    (i j : ι) (v : FiberSpace (B × C) (U × V)) : FiberSpace (B × C) (U × V) :=
  WithLp.toLp 2 fun w => (∑ a, M.p (w.1, a) * h i a * h j a) • v w

theorem gramAction_eq {ι : Type*} (M : TwoCopy ρ B C R) (h : ι → R → ℝ)
    (i j : ι) (v : FiberSpace (B × C) (U × V)) :
    gramAction M.p (project (U × V) Prod.fst) h i j v = M.conditionalVector h i j v := by
  apply PiLp.ext
  intro w
  let π : FiberSpace (B × C) (U × V) →ₗ[ℝ] EuclideanSpace ℝ (U × V) :=
    PiLp.projₗ (𝕜 := ℝ) 2 _ w
  have hv (u : FiberSpace (B × C) (U × V)) : π u = u w := rfl
  rw [← hv]
  simp only [gramAction, map_sum, map_smul]
  simp only [hv, project_apply, conditionalVector, PiLp.toLp_apply]
  rw [Finset.sum_eq_single w.1]
  · simp
  · intro b _ hb
    simp [Ne.symm hb]
  · simp

variable [DecidableEq U] [DecidableEq V]

theorem linear (M : TwoCopy ρ B C R) (X : Matrix (U × V) (U × V) ℝ) :
    (ρ * X).trace = weightedPair M.p (act (B × C) X) M.joint M.joint :=
  (congrArg (fun A => (A * X).trace) M.density).trans (joint_trace M.nonneg M.g M.unit M.D X)

theorem domain (M : TwoCopy ρ B C R) (X : Matrix (U × V) (U × V) ℝ) :
    domainPair ρ X X = weightedPair M.p
      ((adjoint (act (B × C) X)).comp (act (B × C) X)) M.joint M.joint :=
  (congrArg (fun A => domainPair A X X) M.density).trans (joint_domain M.nonneg M.g M.unit M.D X)

omit [DecidableEq B] in
theorem range (M : TwoCopy ρ B C R) (X : Matrix (U × V) (U × V) ℝ) :
    rangePair (product ρ) X X = ‖adjoint (act (B × C) X) M.vacuum‖ ^ 2 :=
  (congrArg (fun A => rangePair (product A) X X) M.density).trans (product_range M.copies _ X)

end TwoCopy
end UniqueCFT.Entropy.Kosaki
end
