module

public import UniqueCFT.Analysis.Rigidity.Ward.Recurrence
import Mathlib.Tactic.Abel

/-! Two independent finite offsets of the volume and cutoff levels.
For levels n = k + i + j and l = l₀(k) + i, varying j holds the
lattice radius fixed. Varying i holds the continuum radius fixed.
Thus low inner modes and high exterior modes are removed exactly
without expanding any higher-energy exterior integral. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Ward

open Filter
open scoped Topology

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem average_offset (l : List ℝ) (u : ℕ → V) (k n : ℕ) :
    average l (fun j => u (k+j)) n = average l u (k+n) := by
  induction l generalizing u with
  | nil => rfl
  | cons q l ih =>
    rw [average_cons,average_cons]
    have he : (1-q)⁻¹ • difference q (fun j => u (k+j)) =
        fun j => ((1-q)⁻¹ • difference q u) (k+j) := by
      ext j
      simp only [Pi.smul_apply,difference_apply,Nat.add_assoc]
    rw [he,ih]

theorem Order.offset {q : ℝ} {m : ℕ} {u : ℕ → V} (h : Order q m u) (k : ℕ) :
    Order q m (fun j => u (k+j)) := by
  induction m generalizing u with
  | zero => simp only [Order.zero,Order.zero.mp h]; rfl
  | succ m ih =>
    rw [Order.succ]
    have he : difference q (fun j => u (k+j)) = fun j => difference q u (k+j) := by
      ext j
      simp only [difference_apply,Nat.add_assoc]
    rw [he]
    exact ih (Order.succ.mp h)

theorem Order.cross {q : ℝ} {m : ℕ} {u : ℕ → ℕ → V}
    (h : ∀ j, Order q m (fun i => u i j)) (l : List ℝ) (n : ℕ) :
    Order q m (fun i => Ward.average l (u i) n) := by
  induction l generalizing u with
  | nil => exact h n
  | cons r l ih =>
    apply ih (u := fun i => (1-r)⁻¹ • difference r (u i))
    exact fun j => ((h (j+1)).sub ((h j).smul r)).smul _

theorem eliminate {ι : Type*} {s : Finset ι} {q : ι → ℝ} {m : ι → ℕ}
    {u : ℕ → ℕ → V} {U : ι → ℕ → ℕ → V} {a : V} {l : List ℝ}
    (hl : Window s q m l)
    (hU : ∀ i ∈ s, ∀ k, Order (q i) (m i) (U i k))
    (ht : ∀ j, Tendsto (fun k => u k j + ∑ i ∈ s, U i k j) atTop (𝓝 a)) :
    ∀ j, Tendsto (fun k => average l (u k) j) atTop (𝓝 a) := by
  have hu : ∀ j, Tendsto (fun k => (u k + ∑ i ∈ s, U i k) j) atTop (𝓝 a) := by
    simpa only [Pi.add_apply,Finset.sum_apply] using ht
  intro j
  refine (average_tendsto (u := fun k => u k + ∑ i ∈ s, U i k) hl.clean hu j).congr
    fun k => ?_
  rw [map_add,hl.sum_removed (u := fun i => U i k) (fun i hi => hU i hi k),add_zero]

theorem double_shift {α β : Type*} {s : Finset α} {t : Finset β}
    {q : α → ℝ} {m : α → ℕ} {p : β → ℝ} {n : β → ℕ}
    {U : α → ℕ → ℕ → ℕ → V} {W : β → ℕ → ℕ → ℕ → V}
    {v : ℕ → V} {d : ℕ → ℕ} {a b : V} {l : List ℝ}
    (hq : ∀ i ∈ s, q i ≠ 1) (hp : ∀ i ∈ t, p i ≠ 1)
    (hU : ∀ f ∈ s, ∀ k i, Order (q f) (m f) (fun j => U f k i j))
    (hW : ∀ e ∈ t, ∀ k j, Order (p e) (n e) (fun i => W e k i j))
    (hd : Tendsto d atTop atTop) (hl : 1 ∉ l) (hv : Tendsto (average l v) atTop (𝓝 b))
    (ht : ∀ i j, Tendsto (fun k => v (d k+j) + (∑ e ∈ t, W e k i j) +
      ∑ f ∈ s, U f k i j) atTop (𝓝 a)) : a = b := by
  obtain ⟨A,hA⟩ := window_exists s q m hq
  obtain ⟨B,hB⟩ := window_exists t p n hp
  have ha (i j : ℕ) : Tendsto (fun k => average A v (d k+j) +
      ∑ e ∈ t, average A (W e k i) j) atTop (𝓝 a) := by
    have h := eliminate (u := fun k j => v (d k+j) + ∑ e ∈ t, W e k i j)
      (U := fun f k => U f k i) hA (fun f hf k => hU f hf k i) (ht i) j
    refine h.congr fun k => ?_
    have he : (fun j => v (d k+j) + ∑ e ∈ t, W e k i j) =
        (fun j => v (d k+j)) + ∑ e ∈ t, W e k i := by
      ext j
      simp only [Pi.add_apply,Finset.sum_apply]
    rw [he,map_add,map_sum,Pi.add_apply,average_offset,Finset.sum_apply]
  have hb (j : ℕ) : Tendsto (fun k => average A v (d k+j)) atTop (𝓝 a) := by
    have h := eliminate (u := fun k _ => average A v (d k+j))
      (U := fun e k i => average A (W e k i) j) hB
      (fun e he k => Order.cross (u := W e k) (hW e he k) A j) (fun i => ha i j) 0
    simpa only [average_const hB.clean] using h
  have hc := average_tendsto (u := fun k j => average A v (d k+j)) hl hb 0
  have he := (average_limit hA.clean hv).comp hd
  exact tendsto_nhds_unique hc (he.congr fun k => by
    rw [average_offset,Nat.add_zero,average_commute]
    rfl)

end UniqueCFT.Rigidity.Ward
end
