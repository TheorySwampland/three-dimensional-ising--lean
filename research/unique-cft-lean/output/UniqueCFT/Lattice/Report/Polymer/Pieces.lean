module

public import UniqueCFT.Lattice.Report.Polymer.Change
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Restricting to any finite table gives an exact finite sum of
charged localized readings. The residual after approximation is
inserted as one reading on the whole table. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Polymer

open QFTModel.Ising3D Filter
open scoped Classical Topology

variable {A X Y Z W : Type} {p i : Site} {J I S T : Finset Site} {n m : ℕ}
  {r t C D K L : ℝ}

open Radial (cut pin)

structure Piece (A : Type) where
  sites : Finset Site
  root : (0 : Site) ∈ sites
  length : ℕ
  cover : Cover 0 sites length
  value : (Site → A) → ℂ
  localize : ∀ x y, (∀ i ∈ sites, x i = y i) → value x = value y
  size : ℝ
  nonneg : 0 ≤ size
  norm : ∀ x, ‖value x‖ ≤ size

def Piece.cost (r : ℝ) (b : Piece A) := r^b.length * b.size

theorem Piece.cost_nonneg (hr : 0 ≤ r) (b : Piece A) : 0 ≤ b.cost r :=
  mul_nonneg (pow_nonneg hr _) b.nonneg

def Realizes (r : ℝ) (o : A) (n : ℕ) (f : (Site → A) → ℂ) (C : ℝ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (P : ι → Piece A),
    (∑ i, (P i).cost r) ≤ C ∧ ∀ x, ∑ i, (P i).value x = f (cut o n x)

namespace Realizes

variable {o : A} {f g : (Site → A) → ℂ}

theorem mono (h : Realizes r o n f C) (hc : C ≤ D) : Realizes r o n f D := by
  obtain ⟨ι,F,P,hc',he⟩ := h
  exact ⟨ι,F,P,hc'.trans hc,he⟩

theorem zero : Realizes r o n (0 : (Site → A) → ℂ) 0 :=
  ⟨Empty,inferInstance,fun i => i.elim,by simp,by simp⟩

theorem add (h : Realizes r o n f C) (k : Realizes r o n g D) :
    Realizes r o n (f+g) (C+D) := by
  obtain ⟨ι,F,P,hc,he⟩ := h
  obtain ⟨κ,G,Q,hd,hg⟩ := k
  refine ⟨ι ⊕ κ,inferInstance,Sum.elim P Q,?_,?_⟩
  · rw [Fintype.sum_sum_type]
    exact add_le_add hc hd
  · intro x
    rw [Fintype.sum_sum_type]
    exact congrArg₂ (· + ·) (he x) (hg x)

theorem atom (hc : Cover 0 S m) (hl : ∀ x y, (∀ i ∈ S, x i = y i) → f x = f y)
    (hC : 0 ≤ C) (hb : ∀ x, ‖f (cut o n x)‖ ≤ C) : Realizes r o n f (r^m*C) := by
  let b : Piece A := ⟨insert 0 S,Finset.mem_insert_self _ _,m,hc.root,fun x => f (cut o n x),
    fun x y h => hl _ _ fun i hi => cut_uses o n (h i (Finset.mem_insert_of_mem hi)),C,hC,hb⟩
  exact ⟨Unit,inferInstance,fun _ => b,by rw [Fintype.sum_unique]; exact le_rfl,
    fun _ => by rw [Fintype.sum_unique]⟩

theorem at_cut (hc : Cover 0 (around 0 n) m)
    (hC : 0 ≤ C) (hb : ∀ x, ‖f (cut o n x)‖ ≤ C) : Realizes r o n f (r^m*C) := by
  let b : Piece A := ⟨insert 0 (around 0 n),Finset.mem_insert_self _ _,m,hc.root,
    fun x => f (cut o n x),fun x y h => congrArg f (congrArg (pin o n)
      (funext fun j => h j.val (Finset.mem_insert_of_mem j.property))),C,hC,hb⟩
  exact ⟨Unit,inferInstance,fun _ => b,by rw [Fintype.sum_unique]; exact le_rfl,
    fun _ => by rw [Fintype.sum_unique]⟩

theorem limit [Fintype A] (o : A) (n : ℕ) (hr : 0 < r)
    {d : ℕ → ℝ} {v : ℕ → (Site → A) → ℂ}
    (h : ∀ j, ∀ ε > (0:ℝ), Realizes r o n (v j) (d j+ε))
    (hv : ∀ a, Tendsto (fun j => v j a) atTop (𝓝 (f a)))
    (ht : Tendsto d atTop (𝓝 C)) :
    ∀ ε > (0:ℝ), Realizes r o n f (C+ε) := by
  intro ε he
  obtain ⟨m,hm⟩ := Cover.finite 0 (around 0 n)
  let δ := (ε/3)/r^m
  have hd : 0 < δ := by unfold δ; positivity
  have hp : ∀ᶠ j : ℕ in atTop, ∀ y : Radial.Table A n,
      ‖f (pin o n y) - v j (pin o n y)‖ ≤ δ := by
    refine eventually_all.mpr fun y => ?_
    filter_upwards [Metric.tendsto_nhds.mp (hv (pin o n y)) _ hd] with j hj
    rw [← dist_eq_norm,dist_comm]
    exact hj.le
  obtain ⟨j,hj,hj'⟩ := (hp.and (ht.eventually_le_const
    (show C < C+ε/3 by linarith))).exists
  have h₁ := h j (ε/3) (by positivity)
  have h₂ : Realizes r o n (f-v j) (r^m*δ) := at_cut hm hd.le fun z => hj ((around 0 n).restrict z)
  have h₃ := h₁.add h₂
  rw [add_sub_cancel,show r^m*δ = ε/3 from mul_div_cancel₀ _ (pow_ne_zero m hr.ne')] at h₃
  exact h₃.mono (by linarith)

end Realizes

theorem Controlled.realizes [Fintype A] {f : (Site → A) → ℂ} (h : Controlled r f C)
    (hr : 0 < r) (o : A) (n : ℕ) (he : C < D) : Realizes r o n f D := by
  suffices ∀ ε > (0:ℝ), Realizes r o n f (C+ε) by
    exact (this (D-C) (sub_pos.mpr he)).mono (by linarith)
  have aux {F : Table A Unit Unit} {t : ℝ} (hf : Bound r 0 ∅ F t) :
      ∀ ε > (0:ℝ), Realizes r o n (fun a => F a () ()) (t+ε) := by
    induction hf with
    | zero => exact fun _ h => Realizes.zero.mono (le_add_of_nonneg_right h.le)
    | atom hc _ hl hp hb =>
      intro ε hε
      exact (Realizes.atom hc (fun x y h => congrFun (congrFun (hl x y h) ()) ())
        hp (fun x => by simpa using hb (cut o n x) ())).mono (le_add_of_nonneg_right hε.le)
    | add _ _ ih ig =>
      intro ε hε
      exact ((ih _ (half_pos hε)).add (ig _ (half_pos hε))).mono (by linarith)
    | mono _ hm ih => exact fun ε hε => (ih ε hε).mono (add_le_add_left hm _)
    | limit g d _ hv ht ih => exact Realizes.limit o n hr ih (fun a => hv a () ()) ht
  exact aux h

end UniqueCFT.Report.Polymer
end
