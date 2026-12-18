module
public import StressTensor.Route.Positive

/-! Local relabelings of a single orbit. They are genuine permutations of
finite spin configurations, including when one or both mirrors fix a site. -/

@[expose] public section
noncomputable section
namespace StressTensor.Route

open QFTModel.Ising3D

variable {f : Fold} {R : ℕ} {x y : Site}

/-- A permutation of the finite spin sample space which multiplies each
valid orbit coordinate by a spin-independent sign. -/
structure Action (f : Fold) (R : ℕ) where
  perm : Equiv.Perm (BoxConfig R)
  signed : ∀ x : Site, Valid f R x → ∀ c : Color,
    (∀ τ, Y f R x c (perm τ) = Y f R x c τ) ∨
    (∀ τ, Y f R x c (perm τ) = -Y f R x c τ)

namespace Action

def refl (f : Fold) (R : ℕ) : Action f R where
  perm := Equiv.refl _
  signed _ _ _ := Or.inl fun _ => rfl

def trans (a b : Action f R) : Action f R where
  perm := a.perm.trans b.perm
  signed x hx c := by
    rcases a.signed x hx c with h | h <;> rcases b.signed x hx c with k | k
    · exact Or.inl fun τ => (k _).trans (h τ)
    · exact Or.inr fun τ => (k _).trans (congrArg Neg.neg (h τ))
    · exact Or.inr fun τ => (k _).trans (h τ)
    · exact Or.inl fun τ => (k _).trans ((congrArg Neg.neg (h τ)).trans (neg_neg _))

theorem monomial_sign (a : Action f R) {w : Word} (hw : Allowed f R w) :
    (∀ τ, monomial f R w (a.perm τ) = monomial f R w τ) ∨
    (∀ τ, monomial f R w (a.perm τ) = -monomial f R w τ) := by
  induction w with
  | nil => exact Or.inl fun _ => rfl
  | cons p w ih =>
    have hv : Allowed f R w := fun q hq => hw q (List.mem_cons_of_mem _ hq)
    rcases a.signed p.1 (hw p List.mem_cons_self) p.2 with h | h <;>
        rcases ih hv with k | k
    · left; intro τ; rw [monomial_cons, monomial_cons, h, k]
    · right; intro τ; rw [monomial_cons, monomial_cons, h, k, mul_neg]
    · right; intro τ; rw [monomial_cons, monomial_cons, h, k, neg_mul]
    · left; intro τ; rw [monomial_cons, monomial_cons, h, k, neg_mul_neg]

theorem sq_eq (a : Action f R) (σ : BoxConfig R) (x : Site) (hx : Valid f R x) (c : Color) :
    Y f R x c (a.perm σ) ^ 2 = Y f R x c σ ^ 2 := by
  rcases a.signed x hx c with h | h <;> simp only [h, neg_sq]

end Action

theorem Valid.mem {z : Site} (hx : Valid f R x) (hz : z ∈ orbit f.s f.t x) :
    z ∈ box R := by
  simp only [orbit, Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz with rfl | rfl | rfl | rfl
  · exact hx.2
  · exact f.box_s hx.2
  · exact f.box_t hx.2
  · exact f.box_s (f.box_t hx.2)

theorem Y_congr {σ τ : BoxConfig R} (hy : Valid f R y)
    (h : ∀ z : ↥(box R), z.val ∈ orbit f.s f.t y → σ z = τ z) (c : Color) :
    Y f R y c σ = Y f R y c τ := by
  have he (z : Site) (hz : z ∈ orbit f.s f.t y) :
      localSpin .free σ z = localSpin .free τ z := by
    simp only [localSpin, dite_eq_left (hy.mem hz), h ⟨z, hy.mem hz⟩ hz]
  rw [Y, Y]
  dsimp only
  rw [he y (by simp [orbit]), he (f.s y) (by simp [orbit]),
    he (f.t y) (by simp [orbit]), he (f.s (f.t y)) (by simp [orbit])]

def flipAt (S : Finset Site) (σ : BoxConfig R) (i : ↥(box R)) : Bool :=
  if i.val ∈ S then !(σ i) else σ i

def flipPerm (R : ℕ) (S : Finset Site) : Equiv.Perm (BoxConfig R) :=
  Function.Involutive.toPerm (flipAt S) (by
    intro σ
    funext i
    by_cases hi : i.val ∈ S <;> simp [flipAt, hi])

theorem Y_flip (hx : Valid f R x) (σ : BoxConfig R) (c : Color) :
    Y f R x c (flipPerm R (orbit f.s f.t x) σ) = -Y f R x c σ := by
  have he (z : Site) (hz : z ∈ orbit f.s f.t x) :
      localSpin .free (flipPerm R (orbit f.s f.t x) σ) z = -localSpin .free σ z := by
    change localSpin .free (flipAt (orbit f.s f.t x) σ) z = _
    cases hb : σ ⟨z, hx.mem hz⟩ <;> simp [localSpin, hx.mem hz, flipAt, hz, hb]
  rw [Y, Y]
  dsimp only
  rw [he x (by simp [orbit]), he (f.s x) (by simp [orbit]),
    he (f.t x) (by simp [orbit]), he (f.s (f.t x)) (by simp [orbit])]
  fin_cases c <;> simp [channel] <;> ring

theorem Y_flip_other {S : Finset Site} (hx : Valid f R x) (hy : Valid f R y) (hne : y ≠ x)
    (hs : S ⊆ orbit f.s f.t x) (σ : BoxConfig R) (c : Color) :
    Y f R y c (flipPerm R S σ) = Y f R y c σ := by
  apply Y_congr hy _ c
  intro i hi
  have he : i.val ∉ S := fun h =>
    Finset.disjoint_left.mp (f.separate hy.1 hx.1 hne) hi (hs h)
  change flipAt S σ i = σ i
  simp [flipAt, he]

def negate (hx : Valid f R x) : Action f R where
  perm := flipPerm R (orbit f.s f.t x)
  signed y hy c := by
    by_cases h : y = x
    · subst y
      exact Or.inr fun σ => Y_flip hx σ c
    exact Or.inl fun σ => Y_flip_other hx hy h (Finset.Subset.refl _) σ c

def relabel (f : Fold) (x : Site) (g : Site → Site)
    (hbox : ∀ {y : Site}, y ∈ box R → g y ∈ box R)
    (σ : BoxConfig R) (i : ↥(box R)) : Bool :=
  if i.val ∈ orbit f.s f.t x then σ ⟨g i.val, hbox i.property⟩ else σ i

theorem relabel_involutive (f : Fold) (x : Site) {g : Site → Site}
    (hbox : ∀ {y : Site}, y ∈ box R → g y ∈ box R) (hg : Function.Involutive g)
    (hc : ∀ z ∈ orbit f.s f.t x, g z ∈ orbit f.s f.t x) :
    Function.Involutive (relabel f x g hbox) := by
  intro σ
  funext i
  by_cases hi : i.val ∈ orbit f.s f.t x
  · simp [relabel, hi, hc _ hi, hg i.val]
  simp [relabel, hi]

theorem Y_relabel_other (hx : Valid f R x) (hy : Valid f R y) (hne : y ≠ x)
    {g : Site → Site} (hbox : ∀ {z : Site}, z ∈ box R → g z ∈ box R)
    (σ : BoxConfig R) (c : Color) :
    Y f R y c (relabel f x g hbox σ) = Y f R y c σ := by
  apply Y_congr hy _ c
  intro i hi
  have he := Finset.disjoint_left.mp (f.separate hy.1 hx.1 hne) hi
  simp [relabel, he]

theorem spin_relabel (hx : Valid f R x) {g : Site → Site}
    (hbox : ∀ {z : Site}, z ∈ box R → g z ∈ box R)
    (σ : BoxConfig R) (z : Site) (hz : z ∈ orbit f.s f.t x) :
    localSpin .free (relabel f x g hbox σ) z = localSpin .free σ (g z) := by
  simp [localSpin, hx.mem hz, hbox (hx.mem hz), relabel, hz]

def signS : Color → ℝ := ![1,-1,1,-1]
def signT : Color → ℝ := ![1,1,-1,-1]

theorem Y_s (hx : Valid f R x) (σ : BoxConfig R) (c : Color) :
    Y f R x c (relabel f x f.s f.box_s σ) = signS c * Y f R x c σ := by
  have he := spin_relabel hx (g := f.s) f.box_s σ
  simp only [Y, he x (by simp [orbit]), he (f.s x) (by simp [orbit]),
    he (f.t x) (by simp [orbit]), he (f.s (f.t x)) (by simp [orbit]),
    f.inv_s x, f.inv_s (f.t x)]
  fin_cases c <;> simp [signS, channel] <;> ring

theorem Y_t (hx : Valid f R x) (σ : BoxConfig R) (c : Color) :
    Y f R x c (relabel f x f.t f.box_t σ) = signT c * Y f R x c σ := by
  have he := spin_relabel hx (g := f.t) f.box_t σ
  have hts : f.t (f.s (f.t x)) = f.s x := by rw [← f.comm, f.inv_t x]
  simp only [Y, he x (by simp [orbit]), he (f.s x) (by simp [orbit]),
    he (f.t x) (by simp [orbit]), he (f.s (f.t x)) (by simp [orbit]),
    hts, f.inv_t x, ← f.comm x]
  fin_cases c <;> simp [signT, channel] <;> ring

def swapS (hx : Valid f R x) : Action f R where
  perm := (relabel_involutive f x f.box_s f.inv_s (by
    intro z hz
    simp only [orbit, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> simp [orbit, f.inv_s _])).toPerm _
  signed y hy c := by
    by_cases h : y = x
    · subst y
      change (∀ τ, Y f R x c (relabel f x f.s f.box_s τ) = _) ∨
        (∀ τ, Y f R x c (relabel f x f.s f.box_s τ) = _)
      fin_cases c <;> simp [Y_s hx, signS]
    exact Or.inl fun σ => Y_relabel_other hx hy h f.box_s σ c

def swapT (hx : Valid f R x) : Action f R where
  perm := (relabel_involutive f x f.box_t f.inv_t (by
    intro z hz
    simp only [orbit, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl <;>
      simp [orbit, f.inv_t _, ← f.comm _])).toPerm _
  signed y hy c := by
    by_cases h : y = x
    · subst y
      change (∀ τ, Y f R x c (relabel f x f.t f.box_t τ) = _) ∨
        (∀ τ, Y f R x c (relabel f x f.t f.box_t τ) = _)
      fin_cases c <;> simp [Y_t hx, signT]
    exact Or.inl fun σ => Y_relabel_other hx hy h f.box_t σ c

end StressTensor.Route
end
