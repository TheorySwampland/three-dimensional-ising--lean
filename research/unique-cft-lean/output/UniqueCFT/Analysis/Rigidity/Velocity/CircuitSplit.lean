module

public import UniqueCFT.Analysis.Rigidity.Velocity.CircuitTree
public import UniqueCFT.Analysis.Rigidity.Velocity.CircuitLayer

/-! At a vertical circuit the last unassigned packet has zero net
charge. Include it among the packets without another movement. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity.Circuit

open Finset
open scoped Classical

variable {ι E Y J : Type*} [Fintype ι] [Fintype J]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {P : E →ₗ[ℝ] Y} {L : E →ₗ[ℝ] ℝ} {K : ℝ}


theorem split (P : E →ₗ[ℝ] Y) (L : E →ₗ[ℝ] ℝ)
    (h : ∀ x, ‖x‖ ≤ ‖P x‖ + |L x|) (N : ℕ) :
    ∃ C ≥ (0:ℝ), Cut P L N C := by
  obtain ⟨C,hC,hc⟩ : ∃ C ≥ (0:ℝ), ∀ {ι : Type} [Fintype ι]
      (d : ℕ → ℝ) (n : ℕ) (z : ι → ℕ) (v : ι → E) (w : ι → ℝ) (a b : ℕ),
      (∀ k, 0 ≤ d k) → (∀ i, 0 ≤ w i) → size w ≤ N → Span z w a b → b ≤ n →
      Ready P L 1 d n z v w a b (C*fund d n z (P ∘ v) w a b) :=
    tree h N le_rfl
  refine ⟨C,hC,?_⟩
  intro ι hι d n z v w hd hz hw hsize hnet
  by_cases he : w = 0
  · subst w
    refine ⟨0,0,0,fun j => j.elim0,?_,fun j => j.elim0,fun j => j.elim0,?_⟩
    · simp
    simp [cost_zero]
  obtain ⟨a,b,_,hb,hs⟩ := exists_span hz he
  obtain ⟨r,⟨hr,J,hJ,u,t,hu,he',ht,hg,hm⟩,_,hn⟩ :=
    hc d n z v w a b hd hw hsize hs hb
  rw [hnet,norm_zero,mul_zero] at hn
  have h₀ := norm_le_zero_iff.mp hn
  have h₁ : net (P ∘ v) w = 0 := (net_map P v w).trans hnet
  rw [fund_of_net h₁] at hm
  let e := (Fintype.equivFin (Option J)).symm
  let U (j : Option J) := j.elim r u
  let A (j : Option J) := j.elim b t
  refine ⟨_,(fun j => U (e j)),(fun j => A (e j)),?_,?_,?_,?_,?_⟩
  · intro j
    change ∀ i, 0 ≤ U (e j) i
    cases e j with
    | none => exact hr
    | some i => exact hu i
  · intro i
    rw [e.sum_comp (fun j => U j i),Fintype.sum_option,he',Pi.add_apply,Finset.sum_apply]
    rfl
  · intro j
    change A (e j) ≤ n
    cases e j with
    | none => exact hb
    | some i => exact (mem_Icc.mp (ht i)).2.trans hb
  · intro j
    change ‖P (net v (U (e j)))‖ ≤ |L (net v (U (e j)))|
    cases e j with
    | none => simp [U,h₀]
    | some i => simpa only [U,Option.elim_some,steep,one_mul] using hg i
  rw [e.sum_comp (fun j => move d n z v (U j) (A j)),Fintype.sum_option]
  exact hm

end UniqueCFT.Rigidity.Velocity.Circuit
end
