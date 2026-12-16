module

public import UniqueCFT.Lattice.Report.OddRatio
public import UniqueCFT.Lattice.Report.ReverseFlat

/-! The complete state of a cell used in one physical coarse step.
The auxiliary record consists of every fine letter assigned to this
cell. Its law conditional on the spins reads no other spin cell. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report

open QFTModel.Ising3D Mixing
open Entropy (Pattern readPattern)
open Seam (cell)
open scoped Classical

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {D s n : ℕ} {V : Allowed P D}

structure Hidden (V : Allowed P D) where
  A : Site → Type
  [finite : ∀ i, Fintype (A i)]
  coins : ∀ i, Pattern (cell D i) → Law (A i)
  report : ∀ i, A i → Law P.menu.A
  identity : ∀ i σ, ((V.copies i).kernel σ) =
    (coins i (readPattern (cell D i) σ)).bind (report i)

attribute [instance] Hidden.finite

namespace Allowed

variable {W : Allowed P s} {U : Allowed P (s*n)}
    {hn : 0 < n} {t : ℝ}

theorem cell_array (W : Allowed P s) (ho : Odd n) (i : Site) :
    (W.array (cell n i)).sites ⊆ cell (s*n) i := by
  intro x hx
  obtain ⟨j,_,hj⟩ := Finset.mem_biUnion.mp hx
  exact Seam.nested ho j.property (W.copies_sites j.val hj)

theorem cell_array_eq (W : Allowed P s) (ho : Odd n) (i : Site) (σ : SpinConfiguration) :
    (W.array (cell n i)).kernel σ =
      (W.array (cell n i)).kernel (extendSpin _ (readPattern (cell (s*n) i) σ)) := by
  apply Instrument.kernel_eq
  intro x hx
  simp [extendSpin, readPattern, W.cell_array ho i hx]

/-- The auxiliary records are whole translated tables of width n. -/
def Follows.hidden (h : W.Follows U hn t) (ho : Odd n) (a : P.menu.A) : Hidden U where
  A i := ↥(cell n i) → P.menu.A
  coins i x := (W.array (cell n i)).kernel (extendSpin _ x)
  report i := (((P.menu.rule U.slot).update hn t P.menu.mark).compile (cell n i) a).law i
  identity i σ := by
    let T := (P.menu.rule U.slot).update hn t P.menu.mark
    refine (h a i σ).trans ((T.next_bind W.copies a i σ).trans ?_)
    exact congrArg (fun q => Law.bind q ((T.compile (cell n i) a).law i))
      (W.cell_array_eq ho i σ)

end Allowed

namespace Hidden

variable (H : Hidden V)

abbrev State (i : Site) := Pattern (cell D i) × H.A i

/-- Weight of the privately sampled letters and the reported symbol
at a fixed spin pattern. -/
def atom (i : Site) (b : P.menu.A) (u : H.State i) : ℝ :=
  (H.coins i u.1).mass u.2 * (H.report i u.2).mass b

theorem atom_pos (i : Site) (b : P.menu.A) (u : H.State i) : 0 < H.atom i b u :=
  mul_pos ((H.coins i u.1).positive _) ((H.report i u.2).positive _)

theorem sum_atom (i : Site) (b : P.menu.A) (σ : SpinConfiguration) :
    ∑ x, H.atom i b (readPattern (cell D i) σ,x) = ((V.copies i).kernel σ).mass b := by
  rw [H.identity]
  rfl

def posterior (i : Site) (b : P.menu.A) (w : Pattern (cell D i)) : Law (H.A i) :=
  (H.coins i w).posterior (H.report i) b

theorem posterior_mass (i : Site) (b : P.menu.A) (σ : SpinConfiguration) (x : H.A i) :
    (H.posterior i b (readPattern (cell D i) σ)).mass x =
      H.atom i b (readPattern (cell D i) σ,x) / ((V.copies i).kernel σ).mass b := by
  rw [H.identity]
  rfl

end Hidden
end UniqueCFT.Report
end
