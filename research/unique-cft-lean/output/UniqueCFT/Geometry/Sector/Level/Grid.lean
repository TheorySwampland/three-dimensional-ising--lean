module

public import UniqueCFT.Geometry.Sector.Level.Interval
import Mathlib.Order.ConditionallyCompleteLattice.Indexed
import Mathlib.Tactic.Linarith

/-! An angular partition with a finite set of seams. Prices are
suprema on closed inner intervals. We never assume continuity of
the price under displacements of an endpoint. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Sector.Level

open Filter Set
open scoped Topology

variable {H : (ℝ → ℝ) → ℝ} {a b c d z : ℝ} {F G : ℝ → ℝ} {A B : Set ℝ}

variable {ι : Type} {i : ι}

structure Grid (ι : Type) where
  zone : ι → Set ℝ
  core : ι → ℕ → Set ℝ
  closed : ∀ i n, IsClosed (core i n)
  subset : ∀ i n, core i n ⊆ zone i
  separate : ∀ i j, i ≠ j → Disjoint (zone i) (zone j)
  insert : ∀ i n, Isolated (zone i) (core i n)
  seams : Finset ℝ
  width : ℕ → ℝ
  positive : ∀ n, 0 < width n
  shrink : Tendsto width atTop (𝓝 0)
  full : ∀ n y, (∀ z ∈ seams, width n ≤ |y-z|) → ∃ i, y ∈ core i n

namespace Grid

variable (g : Grid ι)

def Fits (F : ℝ → ℝ) (t : ι → ℝ) : Prop := ∀ i x, x ∈ g.zone i → F x = t i

def block (c d : ℝ) (i : ι) (n : ℕ) : ℝ → ℝ := restrict c (g.core i n) (flat d)

theorem block_band (hd : d ∈ Icc c b) (i : ι) (n : ℕ) :
    Band c b (g.block c d i n) := (flat_band hd).restrict (g.closed i n)

theorem block_in {n : ℕ} {x : ℝ} (hx : x ∈ g.core i n) : g.block c d i n x = d :=
  restrict_in hx

theorem block_out {n : ℕ} {x : ℝ} (hx : x ∉ g.core i n) : g.block c d i n x = c :=
  restrict_out hx

def price (H : (ℝ → ℝ) → ℝ) (c d : ℝ) (i : ι) :=
  ⨆ n, cost H c (g.block c d i n)

theorem block_le (h : Laws H) (hc : 0 < c) (hd : c ≤ d) (i : ι) (n : ℕ) :
    cost H c (g.block c d i n) ≤ g.price H c d i := by
  refine le_ciSup (f := fun m => cost H c (g.block c d i m)) ?_ n
  refine ⟨cost H c (flat d), ?_⟩
  rintro _ ⟨m,rfl⟩
  have ht := g.block_band (right_mem_Icc.mpr hd) i m
  exact h.cost_mono hc ht (flat_band (right_mem_Icc.mpr hd)) (fun x => (ht.bounds x).2)

theorem price_le (i : ι) (ht : ∀ n, cost H c (g.block c d i n) ≤ b) :
    g.price H c d i ≤ b := ciSup_le ht

@[simp] theorem price_self (H : (ℝ → ℝ) → ℝ) (c : ℝ) (i : ι) : g.price H c c i = 0 := by
  have he (n : ℕ) : g.block c c i n = flat c := by
    funext x
    simp [block,restrict,flat]
  simp [price, he, cost]

theorem insert_block (h : Laws H) (hc : 0 < c) (hf : Band c d F) (ha : a ∈ Icc c d)
    (hF : ∀ x ∈ g.zone i, F x = c) (n : ℕ) :
    cost H c (F ⊔ g.block c a i n) = cost H c F + cost H c (g.block c a i n) :=
  g.insert i n h hc hf (g.block_band ha i n) hF (fun _ hx => g.block_out hx)

theorem block_other {j : ι} {n : ℕ} {x : ℝ} (hij : i ≠ j) (hx : x ∈ g.zone j) :
    g.block c d i n x = c :=
  g.block_out (fun ht => disjoint_left.mp (g.separate i j hij) (g.subset i n ht) hx)
end Grid

end UniqueCFT.Geometry.Sector.Level
end
