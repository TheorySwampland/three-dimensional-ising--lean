module

public import UniqueCFT.Analysis.Rigidity.Velocity.CircuitCompress
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-! Synchronize scalar allocations at a fixed number of indices.
For all the other indices a single chosen allocation supplies the
weights. The support bound is independent of the size of the path. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity.Circuit

open Finset
open scoped Classical

variable {R ι κ : Type} [Fintype R] [Fintype κ]

private def pick (u : R → κ → ι → ℝ) (σ : ι → R) (j : R × κ) (i : ι) :=
  if j.1 = σ i then u j.1 j.2 i else 0

private theorem pick_sum {u : R → κ → ι → ℝ} (σ : ι → R)
    (hu : ∀ r i, ∑ j, u r j i = 1) (i : ι) : ∑ j, pick u σ j i = 1 := by
  rw [Fintype.sum_prod_type]
  simp only [pick,← ite_sum_zero,hu,sum_ite_eq',mem_univ,ite_true]

theorem axis_sync (R : Type) [Fintype R] (q : ℕ) :
    ∃ N : ℕ, ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (u : R → κ → ι → ℝ)
      (σ : ι → R) (a : Fin q → ι), (∀ r j i, 0 ≤ u r j i) →
      (∀ r i, ∑ j, u r j i = 1) → (∀ r j, size (u r j) ≤ 2) →
      ∃ (m : ℕ) (w : Fin m → ι → ℝ) (t : R → Fin m → κ → ℝ),
        (∀ j i, 0 ≤ w j i) ∧ (∀ i, ∑ j, w j i = 1) ∧ (∀ j, size (w j) ≤ N) ∧
        (∀ r j h, 0 ≤ t r j h) ∧ (∀ r h, ∑ j, t r j h = 1) ∧
        ∀ r j i, r = σ i ∨ i ∈ Set.range a → combine (u r) (t r j) i = w j i := by
  obtain ⟨N,_,_,hc⟩ := compress (EuclideanSpace ℝ (R × Fin q))
  refine ⟨N*2,?_⟩
  intro ι κ _ _ u σ a hu hs hm
  let b (r : R) := pick u (fun _ => r)
  let v := pick u σ
  let G (j : R × κ) : EuclideanSpace ℝ (R × Fin q) :=
    WithLp.toLp 2 fun k => b k.1 j (a k.2) - v j (a k.2)
  have hz : net G 1 = 0 := by
    apply PiLp.ext
    intro k
    change EuclideanSpace.projₗ k (net G 1) = 0
    rw [← net_map]
    change (∑ j, (1:ℝ) * (b k.1 j (a k.2) - v j (a k.2))) = 0
    simp only [one_mul,sum_sub_distrib,b,v,pick_sum _ hs,sub_self]
  obtain ⟨m,r,hr,h1,hsize,hG,_⟩ := hc 0 0 (fun _ => 0) G 1
    (fun _ => le_rfl) (fun _ => le_rfl) (fun _ => zero_le_one) hz
  have hv (j i) : 0 ≤ v j i := ite_nonneg (hu _ _ _) le_rfl
  have hw (j) : size (v j) ≤ 2 := by
    refine le_trans (card_le_card ?_) (hm j.1 j.2)
    intro i hi
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    intro hi'
    exact (mem_filter.mp hi).2 (by simp [v,pick,hi'])
  refine ⟨m,fun j => combine v (r j),fun k j t => r j (k,t),
    fun j => combine_nonneg hv (hr j),
    combine_split (w := 1) (pick_sum σ hs) h1,
    fun j => (size_combine hw (r j)).trans (Nat.mul_le_mul_right _ (hsize j)),
    fun _ j _ => hr j _,fun _ _ => h1 _,?_⟩
  intro k j i hi
  have he : combine (u k) (fun t => r j (k,t)) i = combine (b k) (r j) i := by
    rw [combine_apply,combine_apply,Fintype.sum_prod_type]
    simp only [b,pick,mul_ite,mul_zero,← ite_sum_zero,sum_ite_eq',mem_univ,ite_true]
  rw [he]
  rcases hi with hi|⟨t,rfl⟩
  · simp only [combine_apply,b,v,pick,hi]
  have ht := congrArg (EuclideanSpace.projₗ (k,t) : EuclideanSpace ℝ (R × Fin q) →ₗ[ℝ] ℝ)
    (hG j)
  rw [← net_map,map_zero] at ht
  change (∑ i, r j i * (b k i (a t) - v i (a t))) = 0 at ht
  simp only [mul_sub,sum_sub_distrib,sub_eq_zero] at ht
  simpa only [combine_apply] using ht

end UniqueCFT.Rigidity.Velocity.Circuit
end
