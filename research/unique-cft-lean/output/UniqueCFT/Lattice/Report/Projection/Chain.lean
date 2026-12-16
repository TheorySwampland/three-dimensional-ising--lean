module

public import UniqueCFT.Lattice.Report.Projection.Tower
public import UniqueCFT.Lattice.Report.Projection.Last
public import UniqueCFT.Lattice.Report.Insertion.Operator
public import UniqueCFT.Lattice.Report.Lift.PairTower

/-! Successive reverse readings are represented by bounded insertions
with shrinking physical support. Averaging all private letters gives
the original field test in the new units, at every finite depth. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Projection

open MeasureTheory QFTInfra.Foundation QFTModel.Ising3D Coupling Lift Radial Null
open QFTModel.Ising3D.QuantumFieldTheory
open scoped Classical

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {μ : FieldLaw} {n : ℕ} {w : Weight} {a : P.menu.A} {D : Step P n w a}
    {u : Space P.menu.A} {Δ : ℝ} {K : Kernel P.menu.A} {mesh : ℕ → ℝ}
    {S : Finset Site} {c : Point 2} {r : ℝ} {f : (Site → P.menu.A) → ℝ}

/-- The hypotheses are checked at the single reference instrument.
No assumptions on a family of multi-step block laws are needed. -/
structure Chain (D : Step P n w a) (u : Space P.menu.A) (μ : FieldLaw)
    (Δ : ℝ) (K : Kernel P.menu.A) : Prop where
  fixed : Fixed P D.slot μ n D.positive Δ K
  scale : IsScaleCovariant μ Δ
  after : ∀ᵐ X ∂μ.toMeasure, Lift.after P D.slot K n D.positive Δ (D.gain u) X = K X
  buffer : Buffer P D.slot n
  transfer : D.Transfer u
  tower : ∀ {C : ℝ} {f : (Site → P.menu.A) → ℝ}, BoxBound w C f → Tower μ K D u f

namespace Chain

variable (h : Chain D u μ Δ K)

include h

theorem box (hf : Reads S f) (l : ℕ) :
    ∃ C, BoxBound w C (((D.reverse u)^[l]) f) := by
  have : Nonempty P.menu.A := ⟨a⟩
  induction l with
  | zero => exact hf.boxBound w
  | succ l ih =>
    obtain ⟨C,hc⟩ := ih
    obtain ⟨_,hh⟩ := h.transfer.smooth
    rw [Function.iterate_succ_apply']
    exact ⟨_,(hh hc).boxBound w.cube_decay⟩

theorem step {G : Probe P.menu.A} {U : Set (Point 2)} (hf : Reads S f) (l : ℕ)
    (hG : Represents μ K a (((D.reverse u)^[l]) f) G)
    {T : Finset Site} (hs : Supported U T G) :
    Represents μ K a (((D.reverse u)^[l+1]) f) (nextProbe D u K Δ T G) := by
  obtain ⟨_,hc⟩ := h.box hf l
  obtain ⟨_,_,_,hμ,_⟩ := h.fixed.realized
  obtain ⟨_,_,_,hL⟩ := h.fixed.support
  rw [Function.iterate_succ_apply']
  exact hG.step hμ h.scale hL h.after hs (h.tower hc)

theorem probes (hf : Reads S f) (hs : Near S c r) (l : ℕ) :
    ∃ (T : Finset Site) (G : Probe P.menu.A),
      Near T (Projection.scale (n^l) c) (r/(n:ℝ)^l) ∧
      Supported (Metric.ball (Projection.scale (n^l) c) (2+r/(n:ℝ)^l)) T G ∧
      Represents μ K a (((D.reverse u)^[l]) f) G ∧
      ∀ X, base K a T G X = Null.reading K a S f (((fine n D.positive Δ)^[l]) X) := by
  induction l with
  | zero =>
    have he : Projection.scale 1 c = c := by simp [Projection.scale]
    have : Nonempty P.menu.A := ⟨a⟩
    obtain ⟨B,hb⟩ := hf.boxBound w
    obtain ⟨_,_,_,_,hm⟩ := h.fixed.realized
    rw [pow_zero,pow_zero,div_one,he]
    exact ⟨S,fun x _ => f x,hs,⟨fun _ => measurable_const,fun _ => hf,
      B,fun x _ => hb.size x⟩,represents_start hm a hf,fun _ => rfl⟩
  | succ l ih =>
    obtain ⟨T,G,ht,hg,hr,he⟩ := ih
    have hc : Projection.scale (n^(l+1)) c =
        Projection.scale n (Projection.scale (n^l) c) := by
      rw [Projection.scale,Projection.scale,Projection.scale,smul_smul,pow_succ,Nat.cast_mul,
        mul_inv_rev]
    have hd : r/(n:ℝ)^(l+1) = r/(n:ℝ)^l/n := by rw [pow_succ,div_mul_eq_div_div]
    rw [hc,hd]
    refine ⟨_,_,Near.next D h.buffer ht,probe_next D u h.fixed h.buffer ht hg,
      h.step hf l hr hg,fun X => ?_⟩
    rw [nextProbe_base D u K Δ hg.reads,he,Function.iterate_succ_apply]

end Chain
end UniqueCFT.Report.Projection
end
