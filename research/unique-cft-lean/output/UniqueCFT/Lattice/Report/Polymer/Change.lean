module

public import UniqueCFT.Lattice.Report.Polymer.Tail

/-! The atomic norm is stable under complex conjugation and
sitewise changes of the displayed letters. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Polymer

open QFTModel.Ising3D Filter
open scoped Classical Topology

variable {A X Y Z W : Type} {p i : Site} {J I S T : Finset Site} {n m : ℕ}
  {r t C D K L : ℝ}

namespace Bound

variable [Fintype Y] {f : Table A X Y}

theorem precompose (h : Bound r p J f C) (u : (Site → Z) → (Site → A))
    (hu : ∀ x y i, x i = y i → u x i = u y i) :
    Bound r p J (fun x => f (u x)) C := by
  induction h with
  | zero => exact .zero
  | atom hc hs hl hp hb =>
    exact .atom hc hs (fun x y he => hl _ _ fun i hi => hu x y i (he i hi)) hp (fun x => hb (u x))
  | add _ _ ih ig => exact ih.add ig
  | mono _ h ih => exact ih.mono h
  | limit g d _ hv ht ih =>
    exact .limit (fun n x => g n (u x)) d ih (fun x => hv (u x)) ht

theorem change (h : Bound r p J f C) (u : ℂ →L[ℝ] ℂ) (hu : ∀ z, ‖u z‖ ≤ ‖z‖) :
    Bound r p J (fun a x y => u (f a x y)) C := by
  induction h with
  | zero =>
    have he : (fun a x y => u ((0:Table A X Y) a x y)) = 0 := by funext; simp
    rw [he]
    exact .zero
  | atom hc hs hl hp hb =>
    refine .atom hc hs ?_ hp fun a x => (Finset.sum_le_sum fun _ _ => hu _).trans (hb a x)
    intro a b he
    funext x y
    exact congrArg u (congrFun (congrFun (hl a b he) x) y)
  | @add f g C D _ _ ih ig =>
    have he : (fun a x y => u ((f+g) a x y)) =
        (fun a x y => u (f a x y)) + (fun a x y => u (g a x y)) := by
      funext; simp
    rw [he]
    exact ih.add ig
  | mono _ h ih => exact ih.mono h
  | limit g d _ hv ht ih =>
    exact .limit (fun n a x y => u (g n a x y)) d ih
      (fun a x y => (u.continuous.tendsto _).comp (hv a x y)) ht

end Bound

namespace Controlled

variable {f : (Site → A) → ℂ}

theorem precompose (h : Controlled r f C) (u : (Site → Z) → (Site → A))
    (hu : ∀ x y i, x i = y i → u x i = u y i) :
    Controlled r (fun x => f (u x)) C := Bound.precompose h u hu

theorem change (h : Controlled r f C) (u : ℂ →L[ℝ] ℂ) (hu : ∀ z, ‖u z‖ ≤ ‖z‖) :
    Controlled r (fun a => u (f a)) C := Bound.change h u hu

theorem conj (h : Controlled r f C) : Controlled r (fun a => star (f a)) C :=
  h.change Complex.conjCLE.toContinuousLinearMap (fun z => by simp)

theorem cut_estimate (h : Controlled r f C) (hr : 1 < r) (a : A) (m : ℕ) (x : Site → A) :
    ‖f x - f (Radial.cut a m x)‖ ≤ 2*C*(1/r)^m :=
  (Bound.tail_le h le_rfl hr a m).norm_le le_rfl x () ()

end Controlled

end UniqueCFT.Report.Polymer
end
