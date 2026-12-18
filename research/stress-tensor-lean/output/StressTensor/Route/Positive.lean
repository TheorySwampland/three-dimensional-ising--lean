module

public import StressTensor.Route.Basic

/-! Positive polynomials in the folded spin coordinates. The local degree
bound concerns just one orbit, independently of the size of the box. -/

@[expose] public section
noncomputable section
namespace StressTensor.Route

open QFTModel.Ising3D

abbrev Word := List (Site × Color)

def Allowed (f : Fold) (R : ℕ) (w : Word) : Prop := ∀ p ∈ w, Valid f R p.1

def countAt (x : Site) (w : Word) : ℕ := w.countP (fun p => p.1 == x)

def monomial (f : Fold) (R : ℕ) (w : Word) (σ : BoxConfig R) : ℝ :=
  (w.map (fun p => Y f R p.1 p.2 σ)).prod

@[simp] theorem monomial_nil (f : Fold) (R : ℕ) (σ : BoxConfig R) :
    monomial f R [] σ = 1 := rfl

@[simp] theorem monomial_cons (f : Fold) (R : ℕ) (p : Site × Color) (w : Word)
    (σ : BoxConfig R) :
    monomial f R (p :: w) σ = Y f R p.1 p.2 σ * monomial f R w σ := by
  simp [monomial]

@[simp] theorem monomial_append (f : Fold) (R : ℕ) (w v : Word) (σ : BoxConfig R) :
    monomial f R (w ++ v) σ = monomial f R w σ * monomial f R v σ := by
  simp [monomial]

/-- A finite nonnegative combination of words of local degree at most n. -/
inductive Positive (f : Fold) (R : ℕ) (x : Site) (n : ℕ) : (BoxConfig R → ℝ) → Prop where
  | word (w : Word) (h : Allowed f R w) (b : countAt x w ≤ n) : Positive f R x n (monomial f R w)
  | add {F G} (hF : Positive f R x n F) (hG : Positive f R x n G) :
      Positive f R x n (fun σ => F σ + G σ)
  | smul {F} {a : ℝ} (ha : 0 ≤ a) (hF : Positive f R x n F) :
      Positive f R x n (fun σ => a * F σ)

/-- A polynomial with nonnegative coefficients in the legal chamber variables. -/
def Good (f : Fold) (R : ℕ) (F : BoxConfig R → ℝ) : Prop :=
  ∃ n, Positive f R 0 n F

variable {f : Fold} {R n m : ℕ} {x y : Site} {F G : BoxConfig R → ℝ}

theorem Allowed.append {w v : Word} (hw : Allowed f R w) (hv : Allowed f R v) :
    Allowed f R (w ++ v) := fun p h => (List.mem_append.mp h).elim (hw p) (hv p)

namespace Positive

theorem mono (hF : Positive f R x n F) (b : n ≤ m) : Positive f R x m F := by
  induction hF with
  | word w h d => exact .word w h (d.trans b)
  | add _ _ ih ig => exact ih.add ig
  | smul ha _ ih => exact ih.smul ha

theorem good (hF : Positive f R x n F) : Good f R F := by
  induction hF with
  | word w h _ => exact ⟨_, .word w h le_rfl⟩
  | add _ _ ih ig =>
    obtain ⟨i, hi⟩ := ih
    obtain ⟨j, hj⟩ := ig
    exact ⟨_, (hi.mono (le_max_left i j)).add (hj.mono (le_max_right i j))⟩
  | smul ha _ ih =>
    obtain ⟨i, hi⟩ := ih
    exact ⟨i, hi.smul ha⟩

theorem one : Positive f R x n (fun _ => 1) := .word [] (by simp [Allowed]) (by simp [countAt])

theorem const {a : ℝ} (ha : 0 ≤ a) : Positive f R x n (fun _ => a) := by
  simpa only [mul_one] using (one (f := f) (R := R) (x := x) (n := n)).smul ha

theorem atom (h : Valid f R y) (i : Color) (b : (if y = x then 1 else 0) ≤ n) :
    Positive f R x n (Y f R y i) := by
  have hw : Allowed f R [(y,i)] := by simpa [Allowed] using h
  have hb : countAt x [(y,i)] ≤ n := by simpa [countAt] using b
  simpa only [show monomial f R [(y,i)] = Y f R y i from by funext σ; simp] using
    (word _ hw hb)

theorem mul_word (hF : Positive f R x n F) {v : Word} (hv : Allowed f R v)
    (b : countAt x v ≤ m) : Positive f R x (n + m) (fun σ => F σ * monomial f R v σ) := by
  induction hF with
  | word w hw d =>
    have he : countAt x (w ++ v) ≤ n + m := by
      rw [countAt, List.countP_append]
      exact Nat.add_le_add d b
    simpa only [show monomial f R (w ++ v) =
      (fun σ => monomial f R w σ * monomial f R v σ) from by funext σ; simp] using
      word _ (hw.append hv) he
  | add _ _ ih ig => simpa only [add_mul] using ih.add ig
  | smul ha _ ih => simpa only [mul_assoc] using ih.smul ha

theorem mul (hF : Positive f R x n F) (hG : Positive f R x m G) :
    Positive f R x (n + m) (fun σ => F σ * G σ) := by
  induction hG with
  | word v hv b => exact hF.mul_word hv b
  | add _ _ ih ig => simpa only [mul_add] using ih.add ig
  | smul ha _ ih => simpa only [mul_left_comm] using ih.smul ha

theorem pow (hF : Positive f R x n F) (k : ℕ) :
    Positive f R x (k * n) (fun σ => F σ ^ k) := by
  induction k with
  | zero => simpa only [pow_zero] using (one (f := f) (R := R) (x := x) (n := 0 * n))
  | succ k ih =>
    simp only [pow_succ, Nat.succ_mul]
    exact ih.mul hF

theorem sum {ι : Type*} (S : Finset ι) {A : ι → BoxConfig R → ℝ}
    (h : ∀ i ∈ S, Positive f R x n (A i)) :
    Positive f R x n (fun σ => ∑ i ∈ S, A i σ) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using
      (const (f := f) (R := R) (x := x) (n := n) (le_refl (0 : ℝ)))
  | insert i S hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem prod {ι : Type*} (S : Finset ι) {A : ι → BoxConfig R → ℝ} {d : ι → ℕ}
    (h : ∀ i ∈ S, Positive f R x (d i) (A i)) :
    Positive f R x (∑ i ∈ S, d i) (fun σ => ∏ i ∈ S, A i σ) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact one
  | insert i S hi ih =>
    simp only [Finset.prod_insert hi, Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).mul
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

end Positive

namespace Good

theorem const {c : ℝ} (hc : 0 ≤ c) : Good f R (fun _ => c) := ⟨0, .const hc⟩

theorem atom (h : Valid f R x) (i : Color) : Good f R (Y f R x i) :=
  ⟨1, .atom h i (by split <;> omega)⟩

theorem add (hF : Good f R F) (hG : Good f R G) : Good f R (fun σ => F σ + G σ) := by
  obtain ⟨n, hn⟩ := hF
  obtain ⟨m, hm⟩ := hG
  exact ⟨_, (hn.mono (le_max_left n m)).add (hm.mono (le_max_right n m))⟩

theorem mul (hF : Good f R F) (hG : Good f R G) : Good f R (fun σ => F σ * G σ) := by
  obtain ⟨n, hn⟩ := hF
  obtain ⟨m, hm⟩ := hG
  exact ⟨_, hn.mul hm⟩

theorem smul {a : ℝ} (hF : Good f R F) (ha : 0 ≤ a) : Good f R (fun σ => a * F σ) := by
  obtain ⟨n, hn⟩ := hF
  exact ⟨_, hn.smul ha⟩

theorem pow (hF : Good f R F) (k : ℕ) : Good f R (fun σ => F σ ^ k) := by
  obtain ⟨n, hn⟩ := hF
  exact ⟨_, hn.pow k⟩

end Good

end StressTensor.Route
end
