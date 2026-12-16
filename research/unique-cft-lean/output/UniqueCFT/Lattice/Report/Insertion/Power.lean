module

public import UniqueCFT.Lattice.Report.Insertion.Index
public import UniqueCFT.Lattice.Report.Insertion.Operator
public import UniqueCFT.Lattice.Report.Insertion.Even
public import UniqueCFT.Lattice.Report.Speed.InputParity

/-! Every power of the fixed-gain derivative is one full sum over
the corresponding fine offsets. Evenness is propagated by the
physical reverse kernel at every intermediate scale. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report

open QFTModel.Ising3D Radial Response.Block
open Projection (bracket symmetry)
open scoped Classical

set_option synthInstance.maxHeartbeats 100000

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {n : ℕ} {w : Weight} {a : P.menu.A} {D : Step P n w a}
    {u : Space P.menu.A} {r C : ℝ} {f : (Site → P.menu.A) → ℝ}

theorem Projection.symmetry_even (a : P.menu.A) (hf : Projection.Decay r C f)
    (hr : w.value^2*r < 1) (he : ∀ x, f (P.menu.flip ∘ x) = f x) :
    symmetry P w a (bracket w a f) = bracket w a f := by
  rw [Projection.symmetry_bracket P w a f hf hr]
  exact congrArg (bracket w a) (funext fun x => by rw [he,add_self_div_two])

namespace Radial.Step.Transfer

variable (ht : D.Transfer u) (hu : u ∈ D.inputs)

include ht hu

theorem even_reverse (hf : Projection.Decay r C f) (hr : w.value^2*r < 1)
    (he : ∀ x, f (P.menu.flip ∘ x) = f x) (k : Site) :
    (∃ B, Projection.Decay (w.value⁻¹^3) B (D.reverse u (f ∘ Projection.shift k))) ∧
      ∀ x, D.reverse u (f ∘ Projection.shift k) (P.menu.flip ∘ x) =
        D.reverse u (f ∘ Projection.shift k) x := by
  obtain ⟨_,hs⟩ := ht.smooth
  have hb := (hf.boxBound hr).translated k
  exact ⟨⟨_,hs hb⟩,D.reverse_even hu hb (fun z => he (Projection.shift k z))⟩

theorem even_step (hf : Projection.Decay r C f) (hr : w.value^2*r < 1)
    (he : ∀ x, f (P.menu.flip ∘ x) = f x) :
    D.evenFixedPart u (bracket w a f) =
      ∑ k : Index n, bracket w a (D.reverse u (f ∘ Projection.shift k.val)) := by
  rw [D.evenFixedPart_apply,Projection.symmetry_even a hf hr he,ht.fixed _ hf hr,map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  obtain ⟨⟨_,hg⟩,he'⟩ := ht.even_reverse hu hf hr he k.val
  exact Projection.symmetry_even _ hg w.cube_decay he'

theorem even_power (hn : Odd n) (hf : Projection.Decay r C f) (hr : w.value^2*r < 1)
    (he : ∀ x, f (P.menu.flip ∘ x) = f x) (l : ℕ) :
    (D.evenFixedPart u ^ l) (bracket w a f) =
      ∑ i : Index (n^l), bracket w a (((D.reverse u)^[l]) (f ∘ Projection.shift i.val)) := by
  induction l generalizing f r C with
  | zero =>
    rw [pow_zero,pow_zero,one_apply_eq_self,
      single_index (fun i => bracket w a (((D.reverse u)^[0]) (f ∘ Projection.shift i)))]
    have he₀ : f ∘ Projection.shift 0 = f := by
      funext x
      rw [Function.comp_apply]
      exact congrArg f (funext fun i => congrArg x (zero_add i))
    rw [he₀]
    rfl
  | succ l ih =>
    rw [pow_succ,mul_apply_eq_comp,ht.even_step hu hf hr he,map_sum,pow_succ' n l,
      nested_index D.positive (pow_pos D.positive l) hn.pow
        (fun i => bracket w a (((D.reverse u)^[l+1]) (f ∘ Projection.shift i)))]
    refine Finset.sum_congr rfl fun i _ => ?_
    obtain ⟨⟨_,hg⟩,he'⟩ := ht.even_reverse hu hf hr he i.val
    rw [ih hg w.cube_decay he']
    refine Finset.sum_congr rfl fun j _ => ?_
    have hm : D.reverse u (f ∘ Projection.shift (i.val + n • j.val)) =
        D.reverse u (f ∘ Projection.shift i.val) ∘ Projection.shift j.val :=
      funext (D.input_moved hu (hf.boxBound hr) i.val j.val)
    rw [Function.iterate_succ_apply,hm]

end Radial.Step.Transfer
end UniqueCFT.Report
end
