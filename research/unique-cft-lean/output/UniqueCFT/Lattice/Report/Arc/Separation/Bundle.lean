module

public import UniqueCFT.Lattice.Report.Arc.Separation.Pair
public import UniqueCFT.Lattice.Report.Arc.PosteriorUnit

/-! Finite products of arbitrary marks, including empty and singleton
products. Evaluation gives the pointwise product without choosing an
ordering of the marks. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Arc.Separation

open QFTModel.Ising3D Null
open scoped Classical TensorProduct

variable {ι τ : Type*} {s : Scale ι} {Y A : Type} [CommRing A] [Algebra ℝ A]

theorem exists_bundle (t : Finset τ) (f : τ → Local A Y) :
    ∃ F : Local A Y, ∀ x, eval x F = ∏ i ∈ t, eval x (f i) := by
  induction t using Finset.induction with
  | empty => exact ⟨unit _ _,fun _ => by rw [eval_unit,Finset.prod_empty]⟩
  | @insert i t hi ih =>
    obtain ⟨F,hF⟩ := ih
    exact ⟨prod A Y (f i) F,fun _ => by rw [eval_prod,hF,Finset.prod_insert hi]⟩

def bundle (t : Finset τ) (f : τ → Local A Y) : Local A Y := (exists_bundle t f).choose

@[simp] theorem eval_bundle (x : Site → Y) (t : Finset τ) (f : τ → Local A Y) :
    eval x (bundle t f) = ∏ i ∈ t, eval x (f i) := (exists_bundle t f).choose_spec x

theorem ReadsBox.bundle {k : ℕ} (t : Finset τ) {f : τ → Local A Y}
    (h : ∀ i ∈ t, ReadsBox k (f i)) : ReadsBox k (Separation.bundle t f) := by
  intro x y hxy
  rw [eval_bundle,eval_bundle]
  exact Finset.prod_congr rfl fun i hi => h i hi x y hxy

theorem Outside.bundle {u : Site} {k : ℕ} (t : Finset τ) {f : τ → Local A Y}
    (h : ∀ i ∈ t, Outside u k (f i)) : Outside u k (Separation.bundle t f) := by
  intro x y hxy
  rw [eval_bundle,eval_bundle]
  exact Finset.prod_congr rfl fun i hi => h i hi x y hxy

variable [FiniteDimensional ℝ A]

@[simp] theorem bundle_empty (f : τ → Local A Y) :
    bundle ∅ f = unit A Y := eval_ext fun _ => by rw [eval_bundle,Finset.prod_empty,eval_unit]

theorem bundle_insert [DecidableEq τ] {i : τ} {t : Finset τ} (hi : i ∉ t)
    (f : τ → Local A Y) :
    bundle (insert i t) f = prod A Y (f i) (bundle t f) :=
  eval_ext fun _ => by rw [eval_bundle,Finset.prod_insert hi,eval_prod,eval_bundle]

theorem bundle_rows (t : Finset τ) {f : ι → τ → Local A Y}
    (h : ∀ i ∈ t, s.coarse.Rows (fun z => f z i)) :
    s.coarse.Rows (fun z => bundle t (f z)) := by
  induction t using Finset.induction with
  | empty => simp only [bundle_empty]; exact s.const_rows _
  | @insert i t hi ih =>
    simp only [bundle_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).prod
      (ih fun k hk => h k (Finset.mem_insert_of_mem hk))

theorem bundle_error (t : Finset τ) {f g : ι → τ → Local A Y}
    (hf : ∀ i ∈ t, s.coarse.Rows (fun z => f z i))
    (hg : ∀ i ∈ t, s.Rows (fun z => f z i - g z i)) :
    s.Rows (fun z => bundle t (f z) - bundle t (g z)) := by
  induction t using Finset.induction with
  | empty => simp only [bundle_empty,sub_self]; exact Scale.Rows.zero _
  | @insert i t hi ih =>
    have hu := hg i (Finset.mem_insert_self _ _)
    have hv : s.coarse.Rows (fun z => g z i) :=
      ((hf i (Finset.mem_insert_self _ _)).sub hu.slow).congr fun _ => sub_sub_cancel _ _
    have ht := fun k (hk : k ∈ t) => hf k (Finset.mem_insert_of_mem hk)
    have hh := ih ht (fun k hk => hg k (Finset.mem_insert_of_mem hk))
    refine ((hu.prod (bundle_rows t (f := f) ht)).add (hh.left hv)).congr fun z => ?_
    simp only [bundle_insert hi,map_sub,LinearMap.sub_apply,sub_add_sub_cancel]

end UniqueCFT.Report.Arc.Separation
end
