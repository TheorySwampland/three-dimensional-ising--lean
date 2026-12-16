module

public import UniqueCFT.Lattice.Report.ReverseParity
public import UniqueCFT.Lattice.Report.Speed.InputShift

/-! Reversing every fine letter is equivalent to reversing the
coarse output before applying the reverse transition. The effect
of the fixed exterior letter vanishes in the full observation limit. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report

open QFTModel.Ising3D Radial Filter
open scoped Classical Topology

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {n s : ℕ} {w v : Weight} {C : ℝ} {f : (Site → P.menu.A) → ℝ}

theorem Allowed.Follows.reverse_parity {W : Allowed P s} {Y : Allowed P (s*n)}
    {hn : 0 < n} {t : ℝ} (h : W.Follows Y hn t) (a : P.menu.A)
    (hf : BoxBound v C f) (x : Site → P.menu.A) :
    W.reverse hn t Y.slot a f (P.menu.flip ∘ x) =
      W.reverse hn t Y.slot a (fun z => f (P.menu.flip ∘ z)) x := by
  have hp := (tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr v.pos.le) v.decay).const_mul C
  rw [mul_zero] at hp
  have hg := hf.flip (P := P)
  apply sub_eq_zero.mp
  apply abs_nonpos_iff.mp
  refine ge_of_tendsto hp (.of_forall fun m => ?_)
  refine le_of_tendsto (((h.bound_limit a hf (P.menu.flip ∘ x)).sub
    (h.bound_limit a hg x)).abs) ?_
  filter_upwards [(P.menu.rule Y.slot).eventually_covers hn t P.menu.mark (box m)] with j hj
  rw [W.back_parity]
  let T := (P.menu.rule Y.slot).update hn t P.menu.mark
  let J := T.inputs (box j)
  let q := ((W.array J).law ν.val).observed (T.compile J a).law (box j) x
  change |q.mean (fun z => f (Update.fill J a (P.menu.flip ∘ z))) -
    q.mean (fun z => f (P.menu.flip ∘ Update.fill J a z))| ≤ _
  rw [← Law.mean_sub]
  exact Law.abs_mean_bound q fun z => hf.localize m _ _ (fun i hi => by
    have hh : i ∈ J := hj hi
    simp [Update.fill,hh])

namespace Radial.Step

variable {a : P.menu.A} (D : Step P n w a) {u : Space P.menu.A}

theorem reverse_parity (hu : u ∈ D.inputs) (hf : BoxBound v C f) (x : Site → P.menu.A) :
    D.reverse u f (P.menu.flip ∘ x) = D.reverse u (fun z => f (P.menu.flip ∘ z)) x := by
  have hg := hf.flip (P := P)
  refine D.inputs_eq hu (D.reverse_continuous (P.menu.flip ∘ x) hf)
    (D.reverse_continuous x hg) ?_
  intro d W Y hy
  rw [hy.reverse_eq _ hf,hy.reverse_eq _ hg,←hy.2]
  exact hy.1.reverse_parity a hf x

theorem reverse_even (hu : u ∈ D.inputs) (hf : BoxBound v C f)
    (he : ∀ z, f (P.menu.flip ∘ z) = f z) (x : Site → P.menu.A) :
    D.reverse u f (P.menu.flip ∘ x) = D.reverse u f x := by
  rw [D.reverse_parity hu hf,funext he]

end Radial.Step
end UniqueCFT.Report
end
