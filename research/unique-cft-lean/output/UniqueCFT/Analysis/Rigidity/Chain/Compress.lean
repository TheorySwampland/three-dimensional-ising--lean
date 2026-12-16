module

public import UniqueCFT.Analysis.Rigidity.Chain.Fill

/-! Simultaneous contraction only along one finite path. The
choices at repeated nonconsecutive vertices need not coincide. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Chain

open Set

variable {E : Type*} [NormedAddCommGroup E]

structure Motion (S : Set E) (v : E → ℝ) (C : ℝ) (n : ℕ) (p : ℕ → E) where
  q : ℕ → ℝ → E
  start : ∀ i ≤ n, q i 0 = 0
  finish : ∀ i ≤ n, q i 1 = p i
  inside : ∀ i ≤ n, ∀ t ∈ Icc (0:ℝ) 1, q i t ∈ S
  height : ∀ i ≤ n, ∀ t ∈ Icc (0:ℝ) 1, v (q i t) ≤ C*v (p i)
  speed : ∀ i ≤ n, ∀ s ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1,
    ‖q i s-q i t‖ ≤ C*‖p i‖*|s-t|
  adjacent : ∀ i < n, ∀ t ∈ Icc (0:ℝ) 1, ‖q (i+1) t-q i t‖ ≤ C*‖p (i+1)-p i‖

def Compresses (S : Set E) (v : E → ℝ) (C : ℝ) : Prop :=
  ∀ (n : ℕ) (p : ℕ → E), (∀ i ≤ n, p i ∈ S) → v (p 0) = 0 → v (p n) = 0 →
    Nonempty (Motion S v C n p)

theorem _root_.UniqueCFT.Rigidity.ControlledCone.compresses {S : Set E} {v : E → ℝ}
    (q : ControlledCone S v) : Compresses S v q.C := by
  intro n p hp _ _
  exact ⟨⟨fun i t => q.path t (p i),fun i hi => q.start _ (hp i hi),
    fun i hi => q.finish _ (hp i hi),fun i hi t ht => q.stays t ht _ (hp i hi),
    fun i hi t ht => q.height t ht _ (hp i hi),fun i hi => q.speed _ (hp i hi),
    fun i hi t ht => q.space t ht _ (hp (i+1) hi) _ (hp i hi.le)⟩⟩

end UniqueCFT.Rigidity.Chain
end
