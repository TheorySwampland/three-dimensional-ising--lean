module

public import UniqueCFT.Lattice.Report.Arc.Wide.Decay
public import UniqueCFT.Lattice.Report.Arc.WideBound
import Mathlib.Tactic.Positivity

/-! Taking a wide posterior mean introduces only a fixed polynomial
factor in the outer radius. The inner power remains arbitrary. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Arc.Wide

open QFTModel.Ising3D Null Radial Instrument
open scoped Classical TensorProduct

variable {I Y A : Type} [Fintype Y] [CommRing A] [Algebra ℝ A]
    [FiniteDimensional ℝ A] {B : Null.Base A} {n : ℕ}
    (w : Weight) (a : Y) (q : A ⊗[ℝ] Space Y) (T : Reading B n Y)
    (x e : Site → Y) {j m : I → ℕ}

theorem small_mean {f : I → (Site → Y) → A}
    (hf : Small (fun z : I × (Site → Y) => j z.1) (fun z => m z.1)
      (fun z => f z.1 z.2)) :
    Small j m (fun s => expect w a q T (j s) x e (f s)) := by
  intro l
  let b := Module.finBasis ℝ A
  let L := fun i => l.comp (LinearMap.mulRight ℝ (b i))
  let U := fun i s => ∑ z, b.coord i (f s (overwrite (box (size n (j s))) e z)) *
    L i (mass w a q T (j s) x e z)
  have he (s) : l (expect w a q T (j s) x e (f s)) = ∑ i, U i s := by
    rw [expect,map_sum]
    unfold U
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ => ?_
    let y := overwrite (box (size n (j s))) e z
    conv_lhs => rw [←b.sum_repr (f s y)]
    rw [Finset.mul_sum,map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [mul_smul_comm,map_smul]; rfl
  simp only [he]
  refine Decays.sum _ (u := U) fun i => ?_
  obtain ⟨d,C,hC,hc⟩ := estimate w a q T (L i)
  obtain ⟨d',hd⟩ := hf (b.coord i)
  refine ⟨d'+d,fun p => ?_⟩
  obtain ⟨D,hD,hd'⟩ := hd p
  refine ⟨D*C,mul_nonneg hD hC,fun s => ?_⟩
  unfold U
  refine (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)).trans ?_
  rw [Finset.mul_sum,pow_add,mul_mul_mul_comm D C]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hc (j s) x e) (by positivity))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun z _ => ?_
  rw [abs_mul,←mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (hd' (s,overwrite (box (size n (j s))) e z)) (abs_nonneg _)

end UniqueCFT.Report.Arc.Wide
end
