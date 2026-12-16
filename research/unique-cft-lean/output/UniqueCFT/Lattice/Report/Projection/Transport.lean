module

public import UniqueCFT.Lattice.Report.Projection.Summation
public import UniqueCFT.Lattice.Report.Speed.InputReindex
public import UniqueCFT.Lattice.Report.Speed.Canonical
import Mathlib.Tactic.Ring

/-! A bounded translated response for every observable with the radial
modulus, on the actual closed input domain. Translation invariance
follows from the residue classes of the entire fine lattice. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Radial.Step

open QFTModel.Ising3D Response.Block Filter
open Projection (bracket)
open scoped Classical Topology

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {n : ℕ} {w : Weight} {a : P.menu.A} (D : Step P n w a)
    {u : Space P.menu.A} {B C K : ℝ}
    {f g : (Site → P.menu.A) → ℝ}

def SmoothReverse (u : Space P.menu.A) (K : ℝ) : Prop :=
  ∀ {C : ℝ} {f : (Site → P.menu.A) → ℝ}, BoxBound w C f →
    Projection.Decay (w.value⁻¹^3) (C*K) (D.reverse u f)

theorem eventually_smooth_reverse (w : Weight) (hw : w.value^3*(3/4)<1) :
    ∀ᶠ n : ℕ in atTop, ∃ K > (0:ℝ), ∀ {ν : CriticalState} {p : NormalizationTest}
      {P : Protocol ν p} {a : P.menu.A} (D : Step P n w a) {u : Space P.menu.A},
      u ∈ D.inputs → D.SmoothReverse u K := by
  obtain ⟨K,hK,hs⟩ := w.reverse_smoothing hw
  filter_upwards [hs] with n hn
  refine ⟨K,hK,?_⟩
  intro ν p P a D u hu C f hf
  refine D.inputs_decay hu (f := fun v => D.reverse v f) (fun x => D.reverse_continuous x hf) ?_
  intro s W Y hy
  have he : D.reverse (W.radial w a) f =
      W.reverse D.positive (D.gain (W.radial w a)) D.slot a f :=
    funext fun x => hy.reverse_eq x hf
  rw [he,←hy.2]
  have hg := hn hy.1 a hf.normalize
  refine ⟨hg.pos,hg.lt,mul_nonneg hf.nonneg hK.le,?_,?_⟩
  · intro x
    rw [hy.1.reverse_scale a hf x,abs_mul,abs_of_nonneg hf.nonneg]
    exact mul_le_mul_of_nonneg_left (hg.bound x) hf.nonneg
  intro m x y hxy
  rw [hy.1.reverse_scale a hf x,hy.1.reverse_scale a hf y,← mul_sub,abs_mul,
    abs_of_nonneg hf.nonneg,mul_assoc]
  exact mul_le_mul_of_nonneg_left (hg.vary m x y hxy) hf.nonneg

theorem input_moved (hu : u ∈ D.inputs) (hf : BoxBound w C f)
    (j i : Site) (x : Site → P.menu.A) :
    D.reverse u (f ∘ Projection.shift (j+n • i)) x =
      D.reverse u (f ∘ Projection.shift j) (Projection.shift i x) := by
  refine D.inputs_eq hu (D.reverse_continuous x (hf.translated _))
    (D.reverse_continuous (Projection.shift i x) (hf.translated _)) ?_
  intro s W Y hy
  refine (hy.moved i x (hf.translated j) (hf.translated _) ?_).trans
    (hy.reverse_eq _ (hf.translated j)).symm
  intro z
  apply congrArg f
  funext k
  rw [Projection.shift,Projection.shift,Projection.shift,add_comm j,add_assoc]

theorem input_reverse_add (hu : u ∈ D.inputs) (hf : BoxBound w C f) (hg : BoxBound w B g)
    (x : Site → P.menu.A) :
    D.reverse u (f+g) x = D.reverse u f x + D.reverse u g x := by
  refine tendsto_nhds_unique (D.expect_limit x hu (hf.add hg))
    (((D.expect_limit x hu hf).add (D.expect_limit x hu hg)).congr fun j => ?_)
  exact (Law.mean_add _ _ _).symm

theorem input_reverse_const (hu : u ∈ D.inputs) (b : ℝ) (x : Site → P.menu.A) :
    D.reverse u (fun _ => b) x = b := by
  refine tendsto_nhds_unique (D.expect_limit x hu (BoxBound.constant w b))
    (tendsto_const_nhds.congr fun j => ?_)
  exact (Law.mean_const _ _).symm

def translatedGap (u : Space P.menu.A) (x : Site → P.menu.A)
    (f : (Site → P.menu.A) → ℝ) (j : Site) :=
  D.reverse u (f ∘ Projection.shift j) x -
    D.reverse u (f ∘ Projection.shift j) (Function.update x 0 a)

def reaction (u : Space P.menu.A) (x : Site → P.menu.A)
    (f : (Site → P.menu.A) → ℝ) : ℝ := ∑' j, D.translatedGap u x f j

variable (hu : u ∈ D.inputs) (hs : D.SmoothReverse u K)
    (x : Site → P.menu.A)

include hu hs in
theorem reaction_read (hf : BoxBound w C f) :
    Summable (D.translatedGap u x f) ∧
    D.reaction u x f =
      ∑ k : Index n, read w x (bracket w a (D.reverse u (f ∘ Projection.shift k.val))) := by
  have hb (k : Index n) := hs (hf.shift_le (cell_subset n k.property))
  have he (k : Index n) (i : Site) : D.translatedGap u x f (k.val + n • i) =
      Projection.change a (D.reverse u (f ∘ Projection.shift k.val)) i x := by
    rw [translatedGap,D.input_moved hu hf,D.input_moved hu hf]
    rfl
  refine ⟨(sum_by_index D.positive (g := D.translatedGap u x f) (fun k =>
    ((hb k).change_summable a x).congr fun i => (he k i).symm)).1,?_⟩
  exact sum_by_bracket D.positive a x w.cube_decay
    (f := fun k => D.reverse u (f ∘ Projection.shift k.val)) hb he

include hu hs in
theorem reaction_measurement : ∃ M, Projection.Measurement w (D.reaction u x) M := by
  let T := Projection.cost w (w.value⁻¹^3)
  refine ⟨(Fintype.card (Index n) : ℝ) * T * (2*w.value^n*K),?_,?_,?_,?_⟩
  · intro f C hf
    have hb (k : Index n) := hs (hf.shift_le (cell_subset n k.property))
    rw [(D.reaction_read hu hs x hf).2]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (g := fun _ => T*(2*C*w.value^n*K))
      (fun k _ => ?_)).trans_eq ?_)
    · rw [(hb k).read_bracket w.cube_decay]
      exact (hb k).total_le w.cube_decay a x
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    ring
  · intro f g C B hf hg
    rw [reaction,reaction,reaction,
      ← (D.reaction_read hu hs x hf).1.tsum_add (D.reaction_read hu hs x hg).1]
    refine tsum_congr fun j => ?_
    have he : (f+g) ∘ Projection.shift j =
        (f ∘ Projection.shift j) + (g ∘ Projection.shift j) := rfl
    rw [translatedGap,translatedGap,translatedGap,he,
      D.input_reverse_add hu (hf.translated j) (hg.translated j),
      D.input_reverse_add hu (hf.translated j) (hg.translated j),add_sub_add_comm]
  · intro b
    have he (j : Site) : D.translatedGap u x (fun _ => b) j = 0 := by
      change D.reverse u (fun _ => b) x - D.reverse u (fun _ => b) _ = 0
      rw [D.input_reverse_const hu,D.input_reverse_const hu,sub_self]
    simp only [reaction,he,tsum_zero]
  intro f C hf j
  rw [reaction,reaction,← (Equiv.addRight j).tsum_eq (D.translatedGap u x f)]
  refine tsum_congr fun k => ?_
  have he : (f ∘ Projection.shift j) ∘ Projection.shift k = f ∘ Projection.shift (k+j) := by
    funext z
    apply congrArg f
    funext t
    rw [Projection.shift,Projection.shift,Projection.shift,add_assoc]
  rw [translatedGap,he]
  rfl

end UniqueCFT.Report.Radial.Step
end
