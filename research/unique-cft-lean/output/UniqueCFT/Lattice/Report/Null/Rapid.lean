module

public import Mathlib.Algebra.Module.Submodule.Basic
public import Mathlib.Algebra.Module.LinearMap.Defs
public import Mathlib.Algebra.Module.Pi
import Mathlib.Tactic.Abel

/-! A rapidly decreasing sequence remains rapidly decreasing when
delayed by one index. Rapid increments have a unique sum with rapid
tails. The formulation permits a countable family of seminorms. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Null

variable (R E : Type) [CommRing R] [AddCommGroup E] [Module R E]

def delay (v : E) (u : ℕ → E) : ℕ → E
  | 0 => v
  | n+1 => u n

structure Rapid where
  sequences : Submodule R (ℕ → E)
  separated : ∀ x : E, (fun _ : ℕ => x) ∈ sequences → x = 0
  delayed : ∀ v u, u ∈ sequences → delay E v u ∈ sequences
  complete : ∀ u : ℕ → E, (fun n => u (n+1) - u n) ∈ sequences →
    ∃ x : E, (fun n => u n - x) ∈ sequences

namespace Rapid

variable {R E} {D : Type} [AddCommGroup D] [Module R D]
    (F : Rapid R E) {u v : ℕ → E} {x y : E}

def Tends (u : ℕ → E) (x : E) : Prop := (fun n => u n - x) ∈ F.sequences

variable {F}

theorem Tends.unique (h : F.Tends u x) (h' : F.Tends u y) : x = y := by
  refine sub_eq_zero.mp (F.separated _ ?_)
  have hh := F.sequences.sub_mem h' h
  change ((fun n => u n - y) - fun n => u n - x) ∈ F.sequences at hh
  convert hh using 1
  funext n
  rw [Pi.sub_apply]
  abel

theorem Tends.add (h : F.Tends u x) (h' : F.Tends v y) :
    F.Tends (fun n => u n + v n) (x+y) := by
  unfold Tends
  simp only [add_sub_add_comm (u _) (v _) x y]
  exact F.sequences.add_mem h h'

theorem Tends.smul (h : F.Tends u x) (c : R) : F.Tends (fun n => c • u n) (c • x) := by
  unfold Tends
  simp only [←smul_sub]
  exact F.sequences.smul_mem c h

theorem linear_limit (F : Rapid R E) (u : ℕ → D →ₗ[R] E)
    (hu : ∀ z, (fun n => u (n+1) z - u n z) ∈ F.sequences) :
    ∃ σ : D →ₗ[R] E, ∀ z, F.Tends (fun n => u n z) (σ z) := by
  choose σ hσ using fun z => F.complete (fun n => u n z) (hu z)
  have ht (z) : F.Tends (fun n => u n z) (σ z) := hσ z
  refine ⟨⟨⟨σ,?_⟩,?_⟩,ht⟩
  · intro z w
    apply (ht (z+w)).unique
    simp only [map_add]
    exact (ht z).add (ht w)
  intro c z
  apply (ht (c • z)).unique
  simp only [map_smul,RingHom.id_apply]
  exact (ht z).smul c

end Rapid
end UniqueCFT.Report.Null
end
