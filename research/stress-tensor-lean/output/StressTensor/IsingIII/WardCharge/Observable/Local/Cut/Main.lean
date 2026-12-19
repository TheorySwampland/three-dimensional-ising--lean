module

public import StressTensor.IsingIII.WardCharge.Observable.Local.Cut.Closed
public import StressTensor.IsingIII.WardCharge.Observable.Local.Orbit.Graph
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! The real unitary orbit of a strict tube vector is differentiable
when its compact real test values satisfy the generator equation.
Testing against a fixed vector then gives the two weak derivatives. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.WardCharge.Observable.Local

open Filter MeasureTheory QFTInfra.Foundation QFTInfra.Foundation.Tube QFTInfra.WightmanAxiom
open QFTModel.Ising3D
open scoped Topology InnerProductSpace

namespace WeakEdge

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {n : ℕ} {Ψ Φ : ComplexConfig 2 n → E} {ψ φ : (Fin n → RealTest) → E}
    {z : ComplexConfig 2 n} (hΨ : WeakEdge Ψ ψ) (hΦ : WeakEdge Φ φ)
    (U : OneParameterUnitaryGroup E)
    (he : ∀ f : Fin n → RealTest, (∀ i, HasCompactSupport ⇑(f i)) →
      (ψ f, φ f) ∈ generatorGraph U)

include hΨ hΦ he

theorem generator_graph (hz : z ∈ forwardTube 2 n) :
    (Ψ z, Φ z) ∈ generatorGraph U :=
  hΨ.mem_closed hΦ _ (closed_generatorGraph U) he hz

theorem hasDerivAt_orbit (hz : z ∈ forwardTube 2 n) :
    HasDerivAt (fun t => U.U t (Ψ z)) (Φ z) 0 :=
  (mem_generatorGraph U _ _).mp (hΨ.generator_graph hΦ U he hz)

theorem hasDerivAt_right (hz : z ∈ forwardTube 2 n) (a : E) :
    HasDerivAt (fun t => ⟪a, U.U t (Ψ z)⟫_ℂ) ⟪a, Φ z⟫_ℂ 0 := by
  simpa only [inner_zero_left, add_zero] using
    (hasDerivAt_const (0 : ℝ) a).inner ℂ (hΨ.hasDerivAt_orbit hΦ U he hz)

theorem hasDerivAt_left (hz : z ∈ forwardTube 2 n) (a : E) :
    HasDerivAt (fun t => ⟪U.U t (Ψ z), a⟫_ℂ) ⟪Φ z, a⟫_ℂ 0 := by
  simpa only [inner_zero_right, zero_add] using
    (hΨ.hasDerivAt_orbit hΦ U he hz).inner ℂ (hasDerivAt_const (0 : ℝ) a)

end WeakEdge
section Matrix

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {κ : Type*} [Fintype κ] (U : κ → OneParameterUnitaryGroup E) (c : κ → ℂ)

/-- A complex linear combination of derivatives of real unitary orbits. -/
def cutDerivative (l r : E) : ℂ :=
  ∑ k, c k * deriv (fun t => ⟪l, (U k).U t r⟫_ℂ) 0

theorem cutDerivative_right_fixed {r : E} (hr : ∀ k t, (U k).U t r = r) (l : E) :
    cutDerivative U c l r = 0 := by
  simp [cutDerivative, hr]

theorem cutDerivative_left_fixed {l : E} (hl : ∀ k t, (U k).U t l = l) (r : E) :
    cutDerivative U c l r = 0 := by
  have h (k : κ) (t : ℝ) : ⟪l, (U k).U t r⟫_ℂ = ⟪l, r⟫_ℂ := by
    calc
      _ = ⟪(U k).U t l, (U k).U t r⟫_ℂ := by rw [hl]
      _ = _ := by
        rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.comp_apply,
          (U k).unitary_left, one_apply_eq_self]
  simp [cutDerivative, h]

variable {n : ℕ} {ι : Type*} {Ψ : ComplexConfig 2 n → E} {ψ : (Fin n → RealTest) → E}
    {F : κ → ι → ComplexConfig 2 n → E} {w : κ → ι → (Fin n → RealTest) → E}
    {z : ComplexConfig 2 n} (hΨ : WeakEdge Ψ ψ) (s : Finset ι)
    (hF : ∀ k, ∀ i ∈ s, WeakEdge (F k i) (w k i))
    (he : ∀ (k : κ) (f : Fin n → RealTest), (∀ i, HasCompactSupport ⇑(f i)) →
      (ψ f, ∑ i ∈ s, w k i f) ∈ generatorGraph (U k))

include hΨ hF he

omit [Fintype κ] in
/-- Each term of the cut formula is an actual real derivative at the
chosen strict tube point. No complex group action is required. -/
theorem WeakEdge.cut_hasDerivAt (hz : z ∈ forwardTube 2 n) (l : E) (k : κ) :
    HasDerivAt (fun t => ⟪l, (U k).U t (Ψ z)⟫_ℂ) ⟪l, ∑ i ∈ s, F k i z⟫_ℂ 0 :=
  hΨ.hasDerivAt_right (WeakEdge.sum s (hF k)) (U k) (he k) hz l

/-- Expansion of a cut as the sum of the varied slots follows from the
real edge graph and the boundary values of individual slot insertions. -/
theorem WeakEdge.cut_derivative (hz : z ∈ forwardTube 2 n) (l : E) :
    cutDerivative U c l (Ψ z) = ∑ i ∈ s, ∑ k, c k * ⟪l, F k i z⟫_ℂ := by
  calc
    _ = ∑ k, c k * ⟪l, ∑ i ∈ s, F k i z⟫_ℂ := by
      unfold cutDerivative
      apply Finset.sum_congr rfl
      intro k _
      rw [(WeakEdge.cut_hasDerivAt (U := U) (hΨ := hΨ) (s := s) (hF := hF) (he := he) hz l k).deriv]
    _ = _ := by
      simp only [inner_sum, Finset.mul_sum]
      rw [Finset.sum_comm]

end Matrix

section Suffix

variable {n : ℕ} {A : Type*} [AddCommGroup A]

/-- A cut precedes the first remaining letter. Both exterior cuts are included. -/
def cutSlots (j : Fin (n + 1)) : Finset (Fin n) :=
  Finset.univ.filter fun i => j ≤ i.castSucc

theorem mem_cutSlots (j : Fin (n + 1)) (i : Fin n) :
    i ∈ cutSlots j ↔ j ≤ i.castSucc := by simp [cutSlots]

theorem cutSlots_zero : cutSlots (0 : Fin (n + 1)) = Finset.univ := by
  ext i
  simp [mem_cutSlots]

theorem cutSlots_last : cutSlots (Fin.last n) = ∅ := by
  ext i
  simp only [mem_cutSlots, Finset.notMem_empty, iff_false]
  exact not_le.mpr (Fin.castSucc_lt_last i)

theorem cutSlots_succ (i : Fin n) :
    cutSlots i.castSucc = insert i (cutSlots i.succ) := by
  ext k
  rw [mem_cutSlots, Finset.mem_insert, mem_cutSlots, Fin.castSucc_le_castSucc_iff,
    Fin.succ_le_castSucc_iff, le_iff_eq_or_lt, eq_comm]

/-- Adjacent cuts differ only by the slot crossed, provided that the
unchanged slots are evaluated in the same coordinates. -/
theorem cut_sub_of_agree (i : Fin n) (f g : Fin n → A) (h : ∀ k, i < k → f k = g k) :
    (∑ k ∈ cutSlots i.castSucc, f k) - (∑ k ∈ cutSlots i.succ, g k) = f i := by
  have hm : i ∉ cutSlots i.succ := by
    rw [mem_cutSlots]
    exact not_le.mpr Fin.castSucc_lt_succ
  have he : ∑ k ∈ cutSlots i.succ, f k = ∑ k ∈ cutSlots i.succ, g k :=
    Finset.sum_congr rfl fun k hk => h k (Fin.succ_le_castSucc_iff.mp ((mem_cutSlots _ _).mp hk))
  rw [cutSlots_succ, Finset.sum_insert hm, he, add_sub_cancel_right]

theorem cut_sub (i : Fin n) (f : Fin n → A) :
    (∑ k ∈ cutSlots i.castSucc, f k) - (∑ k ∈ cutSlots i.succ, f k) = f i :=
  cut_sub_of_agree i f f fun _ _ => rfl

end Suffix

end StressTensor.IsingIII.WardCharge.Observable.Local
end
