module

public import UniqueCFT.Geometry.Sector.Level.Lower
import Mathlib.Tactic.Linarith

/-! Raising the common baseline: all untouched cells may first
be filled independently. The one-sided inequality on a single
cell is an equality since summing it exhausts the height band. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Sector.Level

open Filter Set
open scoped Topology

variable {H : (ℝ → ℝ) → ℝ} {a b c d z : ℝ} {F G : ℝ → ℝ} {A B : Set ℝ}

variable {ι : Type} {i : ι}

namespace Grid
variable (g : Grid ι)

variable [Fintype ι]

theorem raise (h : Laws H) (hc : 0 < c) (hf : Band c d F)
    (hb : b ∈ Icc c d) (T : Finset ι)
    (hF : ∀ i ∉ T, ∀ x ∈ g.zone i, F x = c) :
    cost H c F ≤ (∑ i ∈ T, g.price H c b i) + cost H b (F ⊔ flat b) := by
  classical
  have he := g.lower h hc hf (hf.sup (flat_band hb)) le_sup_left Tᶜ (fun _ => b)
    (fun _ _ => hb) (fun i hi => hF i (Finset.mem_compl.mp hi)) (fun _ _ _ _ => le_sup_right)
  have ht := (Finset.sum_add_sum_compl T (g.price H c b)).trans (g.total h hc hb.1)
  unfold cost at he ht ⊢
  linarith only [he,ht]

theorem price_sub (h : Laws H) (hc : 0 < c) (hb : b ∈ Icc c d) (i : ι) :
    g.price H c d i ≤ g.price H c b i + g.price H b d i := by
  classical
  apply g.price_le
  intro n
  have hf := g.block_band (right_mem_Icc.mpr (hb.1.trans hb.2)) i n
  have he : g.block c d i n ⊔ flat b = g.block b d i n := by
    funext x
    rw [Pi.sup_apply,flat]
    by_cases hx : x ∈ g.core i n
    · rw [g.block_in hx,g.block_in hx,sup_eq_left.mpr hb.2]
    rw [g.block_out hx,g.block_out hx,sup_eq_right.mpr hb.1]
  have hr := g.raise h hc hf hb {i} fun j hj _ hx =>
    g.block_other (fun he => hj (Finset.mem_singleton.mpr he.symm)) hx
  rw [Finset.sum_singleton,he] at hr
  exact hr.trans (add_le_add le_rfl (g.block_le h (hc.trans_le hb.1) hb.2 i n))

theorem price_add (h : Laws H) (hc : 0 < c) (hb : b ∈ Icc c d) (i : ι) :
    g.price H c d i = g.price H c b i + g.price H b d i := by
  by_contra he
  have ht := Finset.sum_lt_sum (s := Finset.univ) (fun j _ => g.price_sub h hc hb j)
    ⟨i,Finset.mem_univ _,lt_of_le_of_ne (g.price_sub h hc hb i) he⟩
  rw [Finset.sum_add_distrib,g.total h hc (hb.1.trans hb.2),g.total h hc hb.1,
    g.total h (hc.trans_le hb.1) hb.2] at ht
  unfold cost at ht
  linarith only [ht]

theorem raised_band (hf : Band c d F) (hb : b ∈ Icc c d) : Band b d (F ⊔ flat b) :=
  ⟨(hf.sup (flat_band hb)).regular,fun x => ⟨le_sup_right,
    sup_le (hf.bounds x).2 hb.2⟩⟩

end Grid

end UniqueCFT.Geometry.Sector.Level
end
