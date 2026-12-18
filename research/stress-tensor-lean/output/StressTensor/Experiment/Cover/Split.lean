module

public import StressTensor.Experiment.Cover.Basic
import UniqueCFT.Conformal.Spectrum.LocalCover

/-! Apply the existing real Schwartz partition of unity to each matrix
entry. All the patches have the same scale and use centers on the
original closed tensor support. The magnetic windows need not be disjoint. -/

@[expose] public section
noncomputable section
namespace StressTensor.Experiment.Cover

open QFTInfra.Foundation Metric QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open UniqueCFT.GNS.Spectrum.Edge (split_test)

variable {m : ℕ} {f : Fin m → RealTest} {H : Point 2 → Tensor} {r : ℝ}

private theorem entry_partition (hH : IsTensorTest H) (hr : 0 < r) (i : Fin 3 × Fin 3) :
    ∃ (s : Finset ↥(tsupport H)) (g : ↥s → RealTest),
      (∀ x, H x i.1 i.2 = ∑ j, g j x) ∧
      ∀ j, HasCompactSupport ⇑(g j) ∧ ∀ x ∈ tsupport ⇑(g j), ‖x-j.val.val‖ < r / 8 := by
  let F : RealTest := (Mollifier.entry_compact hH.1 i.1 i.2).toSchwartzMap (hH.2.2 i.1 i.2)
  obtain ⟨s,g,he,hg⟩ := split_test (f := F)
    (Mollifier.entry_compact hH.1 i.1 i.2) (Mollifier.entry_support H i.1 i.2)
    (fun c => ball c.val (r / 8)) (fun _ => isOpen_ball)
    (fun _ => mem_ball_self (by positivity))
  refine ⟨s,g,fun x => ?_,fun j => ⟨(hg j).1,fun x hx => ?_⟩⟩
  · let E := (BoundedContinuousFunction.evalCLM ℝ x).comp
      (SchwartzMap.toBoundedContinuousFunctionCLM ℝ (Point 2) ℝ)
    change E F = ∑ j, E (g j)
    rw [he,map_sum]
  simpa only [mem_ball,dist_eq_norm] using (hg j).2 hx

theorem split_at (hH : IsTensorTest H) (hr : 0 < r)
    (hsep : ∀ c ∈ tsupport H, ∀ i, ∀ y ∈ tsupport ⇑(f i), r / 2 < ‖y-c‖) :
    ∃ (n : ℕ) (g : Fin n → Patch f),
      H = ∑ i, (g i).test ∧ ∀ i, (g i).r = r ∧ (g i).c ∈ tsupport H := by
  classical
  choose s u hu using entry_partition hH hr
  let ι := (i : Fin 3 × Fin 3) × ↥(s i)
  let P : ι → Patch f := fun a =>
    { A := symmetrize (Matrix.single a.1.1 a.1.2 1)
      symm := symmetric _
      ρ := u a.1 a.2
      c := a.2.val.val
      r := r
      pos := hr
      compact := ((hu a.1).2 a.2).1
      inner := ((hu a.1).2 a.2).2
      outer := hsep _ a.2.val.property }
  let e := (Fintype.equivFin ι).symm
  refine ⟨Fintype.card ι,P ∘ e,?_,fun i => ⟨rfl,(e i).2.val.property⟩⟩
  rw [show (∑ i, ((P ∘ e) i).test) = ∑ a, (P a).test from e.sum_comp (fun a => (P a).test)]
  funext x
  rw [Finset.sum_apply]
  change H x = ∑ a : (i : Fin 3 × Fin 3) × ↥(s i), (P a).test x
  rw [Fintype.sum_sigma,expand (hH.2.1 x)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [(hu i).1 x,Finset.sum_smul]
  rfl

theorem split_common (hH : IsTensorTest H)
    (hs : ∀ x ∈ tsupport H, ∀ i, ∀ y ∈ tsupport ⇑(f i), x ≠ y) :
    ∃ r > (0 : ℝ), ∃ (n : ℕ) (g : Fin n → Patch f),
      H = ∑ i, (g i).test ∧ ∀ i, (g i).r = r ∧ (g i).c ∈ tsupport H := by
  obtain ⟨r,hr,hg⟩ := Mollifier.exterior_neighborhood hH.1 hs
  refine ⟨r,hr,split_at hH hr ?_⟩
  intro c hc i y hy
  exact (half_lt_self hr).trans (hg c (Mollifier.common_support hr Set.Subset.rfl hc) i y hy)

theorem split (hH : IsTensorTest H)
    (hs : ∀ x ∈ tsupport H, ∀ i, ∀ y ∈ tsupport ⇑(f i), x ≠ y) :
    ∃ (n : ℕ) (g : Fin n → Patch f), H = ∑ i, (g i).test := by
  obtain ⟨_,_,n,g,he,_⟩ := split_common hH hs
  exact ⟨n,g,he⟩

end StressTensor.Experiment.Cover
end
