module

public import StressTensor.IsingIII.Conservation.Boundary.Main
public import StressTensor.IsingIII.Conservation.Contact.Periodic
import StressTensor.IsingIII.Conservation.Contact.Patch

/-! # Embedding a finitely supported velocity on a torus -/

@[expose] public section
noncomputable section

namespace StressTensor.IsingIII.Conservation.Lattice

variable {N K r : ℕ} {S V : Finset Loc} {v : Loc → ℝ}

/-- Extend by zero after mapping the finite support into the periodic
lattice. Only the values in the original support can contribute. -/
def embedVelocity (N : ℕ) (V : Finset Loc) (v : Loc → ℝ) : Point N → ℝ :=
  Function.extend (fun x : ↥V => wrap N x.val) (fun x => v x.val) (fun _ => 0)

theorem embedVelocity_outside {a : Point N} (ha : a ∉ V.image (wrap N)) (v : Loc → ℝ) :
    embedVelocity N V v a = 0 := by
  apply Function.extend_apply'
  rintro ⟨x, e⟩
  exact ha (Finset.mem_image.mpr ⟨x.val, x.property, e⟩)

theorem embedVelocity_wrap (hN : 2 * K < N) (hV : V ⊆ cube K)
    (hv : ∀ p, p ∉ V → v p = 0) {x : Loc} (hx : x ∈ cube K) :
    embedVelocity N V v (wrap N x) = v x := by
  by_cases he : x ∈ V
  · have hi : Function.Injective (fun z : ↥V => wrap N z.val) := by
      intro z w eq
      exact Subtype.ext (wrap_inj hN (hV z.property) (hV w.property) eq)
    exact hi.extend_apply (fun z => v z.val) (fun _ => 0) ⟨x, he⟩
  rw [hv _ he]
  apply embedVelocity_outside
  intro e
  obtain ⟨y, hy, eq⟩ := Finset.mem_image.mp e
  exact he (wrap_inj hN (hV hy) hx eq ▸ hy)

private theorem wrapped_in_block {x : Loc} (hx : x ∈ cube K) :
    wrap N x ∈ block 0 K := ⟨x, hx, (zero_add _).symm⟩

/-- The enlarged probe includes all exterior spins to be pinned. The
velocity vanishes around those spins and retains each independent
constant on the neighbourhood of an original probe. -/
theorem flatOn_embedVelocity (hN : 2 * (K + r) < N) (hS : S ⊆ cube K) (hV : V ⊆ cube K)
    (hv : ∀ p, p ∉ V → v p = 0) (hf : Flat r S v) :
    FlatOn r ((block (0 : Point N) (K+r))ᶜ ∪ wrap N '' (S : Set Loc)) (embedVelocity N V v) := by
  have hKV : V ⊆ cube (K+r) := hV.trans (cube_mono (by omega))
  rintro p (ho | ⟨x, hx, rfl⟩) a ha
  · have hp : p ∉ V.image (wrap N) := by
      intro e
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp e
      exact ho (wrapped_in_block (hKV hx))
    have hna : a ∉ V.image (wrap N) := by
      intro e
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp e
      exact ho (block_trans (wrapped_in_block (hV hx)) (block_symm ha))
    rw [embedVelocity_outside hna, embedVelocity_outside hp]
  obtain ⟨z, hz, rfl⟩ := ha
  rw [← wrap_add, embedVelocity_wrap hN hKV hv (add_cube (hS hx) hz),
    embedVelocity_wrap hN hKV hv (cube_mono (by omega) (hS hx)), hf _ hx _ hz]

theorem sum_embedVelocity [NeZero N] (hN : 2 * K < N) (hV : V ⊆ cube K)
    (hv : ∀ p, p ∉ V → v p = 0) (f : Point N → ℝ) :
    (∑ a, embedVelocity N V v a * f a) = ∑ p ∈ V, v p * f (wrap N p) := by
  have hi : Set.InjOn (wrap N) (V : Set Loc) :=
    fun _ hx _ hy e => wrap_inj hN (hV hx) (hV hy) e
  rw [← Finset.sum_subset (Finset.subset_univ (V.image (wrap N)))
    (f := fun a => embedVelocity N V v a * f a) (fun a _ ha => by
      rw [embedVelocity_outside ha, zero_mul]), Finset.sum_image hi]
  exact Finset.sum_congr rfl fun p hp => by rw [embedVelocity_wrap hN hV hv (hV hp)]

end StressTensor.IsingIII.Conservation.Lattice
