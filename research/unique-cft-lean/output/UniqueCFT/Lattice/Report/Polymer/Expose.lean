module

public import UniqueCFT.Lattice.Report.Polymer.Solve

/-! A displayed letter can also reveal the exterior hidden state.
The atomic bound then controls dependence on arbitrary fixed boundary
patterns by the same estimate used for ordinary distant letters. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Polymer

open QFTModel.Ising3D Filter
open scoped Classical Topology

variable {A X Y Z W : Type} {p i : Site} {J I S T : Finset Site} {n m : ℕ}
  {r t C D K L : ℝ}

variable {H : Site → Type} [∀ i, Fintype (H i)] {a b : Site → A} {u v : HiddenState H}

variable {ι : Type} {U V : Finset ι}

variable {B : Type}

structure Reveal (A B : Type) (H : Site → Type) (J : Finset Site) where
  showAt : Site → B → A
  fixAt : ∀ i, B → H i → H i
  inside : ∀ i ∈ J, ∀ b x, fixAt i b x = x

namespace Reveal

variable (R : Reveal A B H J)

def display (a : Site → B) (i : Site) := R.showAt i (a i)

def state (a : Site → B) (x : HiddenState H) : HiddenState H :=
  fun i => R.fixAt i (a i) (x i)

def density (w : Density A H) : Density B H :=
  fun a x => w (R.display a) (R.state a x)

variable {w : Density A H}

omit [∀ i, Fintype (H i)] in
theorem supported (h : Density.Supported S w) : Density.Supported S (R.density w) :=
  fun a b x y ha hx => h (R.display a) (R.display b) (R.state a x) (R.state b y)
    (fun i hi => congrArg (R.showAt i) (ha i hi))
    (fun i hi => congrArg₂ (R.fixAt i) (ha i hi) (hx i hi))

omit [∀ i, Fintype (H i)] in
theorem fill_state (hi : I ⊆ J) (a : Site → B) (x : HiddenState H) (z : Patch H I) :
    R.state a (fill x z) = fill (R.state a x) z := by
  funext i
  by_cases h : i ∈ I
  · rw [state,fill_mem _ _ h,fill_mem _ _ h,R.inside _ (hi h)]
  simp only [state,fill_out _ _ h]

theorem mass (w : Density A H) (hi : I ⊆ J) (a : Site → B) (x : HiddenState H) :
    (R.density w).mass I a x = w.mass I (R.display a) (R.state a x) :=
  Finset.sum_congr rfl fun z _ => congrArg _ (R.fill_state hi a x z)

omit [∀ i, Fintype (H i)] in
theorem update_state (hi : i ∈ J) (a : Site → B) (x : HiddenState H) (t : H i) :
    R.state a (Function.update x i t) = Function.update (R.state a x) i t := by
  funext j
  by_cases he : j = i
  · subst j
    simp [state,R.inside i hi]
  simp only [state,Function.update_of_ne he]

theorem field (w : Density A H) (hI : I ⊆ J) (hi : i ∈ I)
    (a : Site → B) (x : HiddenState H) :
    (R.density w).field I i a x = w.field I i (R.display a) (R.state a x) := by
  funext z
  rw [Density.field,Density.field,R.mass _ ((Finset.erase_subset i I).trans hI),
    R.mass _ hI,R.update_state (hI hi)]

theorem reference (h : Density.Reference w J) : Density.Reference (R.density w) J := by
  constructor
  · intro I hi a x
    rw [R.mass _ hi]
    exact h.live _ hi _ _
  · intro I hI i hi a x
    rw [R.field _ ((cavity_sub _ _).trans hI) (cavity_mem hi)]
    exact h.bounded I hI i hi _ _
  · intro I hI i hi a b he
    funext x
    rw [R.field _ ((cavity_sub _ _).trans hI) (cavity_mem hi),
      R.field _ ((cavity_sub _ _).trans hI) (cavity_mem hi)]
    rw [h.display I hI i hi (R.display a) (R.display b)
      (fun j hj => congrArg (R.showAt j) (he j hj))]
    exact h.hidden I hI i hi _ _ _ fun j hj =>
      congrArg (fun z => R.fixAt j z (x j)) (he j hj)
  · intro I hI i hi a x y he
    rw [R.field _ ((cavity_sub _ _).trans hI) (cavity_mem hi),
      R.field _ ((cavity_sub _ _).trans hI) (cavity_mem hi)]
    exact h.hidden I hI i hi _ _ _ fun j hj => congrArg (R.fixAt j _) (he j hj)
  intro I hI i hi a x y he
  rw [R.field _ ((cavity_sub _ _).trans hI) (cavity_mem hi),
    R.field _ ((cavity_sub _ _).trans hI) (cavity_mem hi)]
  exact h.stable I hI i hi _ _ _ fun j hj ht => congrArg (R.fixAt j _) (he j hj ht)

def gate (g : Gate A H) : Gate B H where
  sites := g.sites
  length := g.length
  value := R.density g.value
  size := g.size
  norm _ _ := g.norm _ _
  nonneg := g.nonneg
  localize := R.supported g.localize
  cover := g.cover

theorem bound [Fintype B] (o : B) (u : HiddenState H)
    (hw : Density.Reference w J) (hs : Density.Supported S w)
    {G : ι → Gate A H} (hl : Gate.Light G U) (hv : Gate.Valid G U) (hi : i ∈ J) :
    Bound radius i ∅ (fun a x =>
      (w * Gate.active G U).field J i (R.display a) (R.state a x)) budget := by
  have ht := Gate.regular o u (R.supported hs) (R.reference hw)
    (G := R.gate ∘ G) (U := U) (fun j => hl j) (fun j hj _ _ => hv j hj _ _)
  have h₁ := ht.fields _ (Finset.Subset.refl _) i hi
  have he : (R.density (w * Gate.active G U)).field J i =
      fun a x => (w * Gate.active G U).field J i (R.display a) (R.state a x) :=
    funext fun a => funext fun x => R.field _ (Finset.Subset.refl _) hi a x
  rw [← he]
  exact h₁

end Reveal

end UniqueCFT.Report.Polymer
end
