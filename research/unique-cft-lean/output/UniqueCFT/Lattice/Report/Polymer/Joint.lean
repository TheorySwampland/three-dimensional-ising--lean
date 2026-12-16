module

public import UniqueCFT.Lattice.Report.Polymer.Expose
public import UniqueCFT.Lattice.Report.Polymer.Change

/-! Uniform decay in exterior hidden data. Each site can use one extra
letter storing its chosen boundary value. This lets the same atomic
estimate compare arbitrary pinned boundaries of the finite model. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Polymer

open QFTModel.Ising3D Filter
open scoped Classical Topology

variable {A X Y Z W : Type} {p i : Site} {J I S T : Finset Site} {n m : ℕ}
  {r t C D K L : ℝ}

variable {H : Site → Type} [∀ i, Fintype (H i)] {a b : Site → A} {u v : HiddenState H}

variable {ι : Type} {U V : Finset ι}

theorem Bound.extract {f : Table A X Unit} (h : Bound r 0 ∅ f C) (x : X) :
    Controlled r (fun a => f a x ()) C := by
  induction h with
  | zero => exact .zero
  | atom hc _ hl hp hb =>
    exact Controlled.atom hc (fun a b he => congrFun (congrFun (hl a b he) x) ())
      hp (fun a => by simpa using hb a x)
  | add _ _ ih ig => exact ih.add ig
  | mono _ h ih => exact ih.mono h
  | limit g d _ hv ht ih =>
    exact Controlled.limit (fun n a => g n a x ()) d ih (fun a => hv a x ()) ht

theorem Bound.reading [Fintype Y] {f : Table A X Y} (h : Bound r 0 ∅ f C)
    (hr : 0 ≤ r) (x : X) (g : A → Y → ℂ) (hk : 0 ≤ K) (hg : ∀ a y, ‖g a y‖ ≤ K) :
    Controlled r (fun a => ∑ y, f a x y * g (a 0) y) (C*(r^8*K)) := by
  let b : Table A (X × Option Y) Unit :=
    fun a v _ => v.2.elim (0:ℂ) (g (a 0))
  have hb : Bound r 0 ∅ b (r^8*K) := by
    refine .atom (core_cover 0) (Finset.empty_subset _) ?_ hk ?_
    · intro a b' he
      have h₀ : (0:Site) ∈ around 0 3 := mem_around.mpr (by
        rw [sub_self,ConstructiveQFT.Model.Ising3D.ScalingLimit.latticeRadius_eq_zero.mpr rfl]
        decide)
      funext v z
      simp only [b,he 0 h₀]
    · rintro a ⟨v,_|y⟩
      · simpa [b] using hk
      simpa [b] using hg (a 0) y
  have hf : Bound r 0 ∅ (fun a (v : X × Option Y) => f a v.1) C := by
    induction h with
    | zero => exact .zero
    | atom hc hs hl hp hh =>
      exact .atom hc hs (fun a b he => funext fun v => congrFun (hl a b he) v.1)
        hp (fun a v => hh a v.1)
    | add _ _ ih ig => exact ih.add ig
    | mono _ h ih => exact ih.mono h
    | limit g d _ hv ht ih =>
      exact .limit (fun n a v => g n a v.1) d ih (fun a v => hv a v.1) ht
  exact (hf.average hb hr (Finset.mem_insert_self _ _) (fun v y => (v.1,some y))).extract (x,none)

namespace Density

variable {w : Density A H}

theorem field_agree (hs : Supported S w) (_hi : i ∈ I)
    (h : ∀ j ∈ S, j ∉ I → u j = v j) (a : Site → A) : w.field I i a u = w.field I i a v := by
  funext y
  refine congrArg₂ (· / ·) (Finset.sum_congr rfl fun z _ => hs _ _ _ _ (fun _ _ => rfl) ?_)
    (Finset.sum_congr rfl fun z _ => hs _ _ _ _ (fun _ _ => rfl) ?_)
  · intro j hj
    by_cases he : j = i
    · subst j
      simp [fill]
    by_cases hj' : j ∈ I
    · simp [fill,he,hj']
    simp [fill,he,hj',h _ hj hj']
  · intro j hj
    by_cases hj' : j ∈ I
    · simp [fill,hj']
    simp [fill,hj',h _ hj hj']

def observation (w : Density A H) (J : Finset Site) (g : A → H 0 → ℂ)
    (a : Site → A) (x : HiddenState H) := ∑ y, w.field J 0 a x y * g (a 0) y

theorem observation_bound (h : Regular w J radius budget) (h₀ : 0 ∈ J)
    (g : A → H 0 → ℂ) (hk : 0 ≤ K) (hg : ∀ a y, ‖g a y‖ ≤ K) (x : HiddenState H) :
    Controlled radius (fun a => observation w J g a x) (budget*(radius^8*K)) :=
  (h.fields _ (Finset.Subset.refl _) 0 h₀).reading (zero_le_one.trans radius_gt.le) x g hk hg

end Density

def augment (A : Type) (H : Site → Type) (J S : Finset Site) :
    Reveal A (A × Patch H S) H J where
  showAt _ b := b.1
  fixAt i b x := if i ∈ J then x else if h : i ∈ S then b.2 ⟨i,h⟩ else x
  inside _ hi _ _ := ite_eq_left hi

def encode (J S : Finset Site) (a : Site → A) (u v : HiddenState H) :
    Site → A × Patch H S :=
  fun i => (a i,fun k => if i ∈ J then u k.val else v k.val)

theorem augmented_read {w : Density A H} (h : Density.Supported S w) (h₀ : 0 ∈ J)
    (g : A → H 0 → ℂ) (a : Site → A) (u v : HiddenState H) :
    let R := augment A H J S
    let b := encode J S a u v
    w.observation J g (R.display b) (R.state b u) = w.observation J g a v := by
  intro R b
  have hh (i) (hi : i ∈ S) (ho : i ∉ J) : R.state b u i = v i := by
    simp [R,b,Reveal.state,augment,encode,hi,ho]
  rw [Density.observation,Density.observation,Density.field_agree h h₀ hh]
  rfl

end UniqueCFT.Report.Polymer
end
