module

public import UniqueCFT.Lattice.Report.Polymer.Divide

/-! Scalar specialization of the atomic ball of rooted tables. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Polymer

open QFTModel.Ising3D Filter
open scoped Classical Topology

variable {A X Y Z W : Type} {p i : Site} {J I S T : Finset Site} {n m : ℕ}
  {r t C D K L : ℝ}

def Controlled (r : ℝ) (f : (Site → A) → ℂ) (C : ℝ) :=
  Bound r 0 ∅ (fun a (_ : Unit) (_ : Unit) => f a) C

namespace Controlled

variable {f g : (Site → A) → ℂ}

theorem zero : Controlled r (0 : (Site → A) → ℂ) 0 := Bound.zero

theorem nonneg (h : Controlled r f C) (hr : 0 ≤ r) : 0 ≤ C := Bound.nonneg h hr

theorem norm_le (h : Controlled r f C) (hr : 1 ≤ r) (a : Site → A) :
    ‖f a‖ ≤ C := Bound.norm_le h hr a () ()

theorem mono (h : Controlled r f C) (hc : C ≤ D) : Controlled r f D := Bound.mono h hc

theorem add (h : Controlled r f C) (k : Controlled r g D) :
    Controlled r (f+g) (C+D) := Bound.add h k

theorem sub (h : Controlled r f C) (k : Controlled r g D) :
    Controlled r (f-g) (C+D) := Bound.sub h k

theorem neg (h : Controlled r f C) : Controlled r (-f) C := Bound.neg h

theorem smul (h : Controlled r f C) (c : ℂ) :
    Controlled r (c • f) (‖c‖*C) := Bound.scale h c

theorem mul (h : Controlled r f C) (k : Controlled r g D) (hr : 0 ≤ r) :
    Controlled r (f*g) (C*D) := Bound.times h k hr

theorem smaller (h : Controlled r f C) (ht : 0 ≤ t) (hr : t ≤ r) :
    Controlled t f C := Bound.smaller h ht hr

theorem limit (g : ℕ → (Site → A) → ℂ) (d : ℕ → ℝ)
    (hg : ∀ n, Controlled r (g n) (d n))
    (hv : ∀ a, Tendsto (fun n => g n a) atTop (𝓝 (f a)))
    (ht : Tendsto d atTop (𝓝 C)) : Controlled r f C :=
  Bound.limit (fun n a _ _ => g n a) d hg (fun a _ _ => hv a) ht

theorem approach (h : ∀ ε > (0:ℝ), Controlled r f (C+ε)) : Controlled r f C :=
  Bound.approach h

theorem atom (hs : Cover 0 S m) (hf : ∀ a b, (∀ i ∈ S, a i = b i) → f a = f b)
    (hc : 0 ≤ C) (hb : ∀ a, ‖f a‖ ≤ C) : Controlled r f (r^m*C) := by
  exact Bound.atom hs (Finset.empty_subset _) (fun a b h => by rw [hf a b h]) hc
    (fun a _ => by simpa using hb a)

end Controlled

end UniqueCFT.Report.Polymer
end
