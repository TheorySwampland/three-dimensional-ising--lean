module

public import UniqueCFT.Lattice.Report.Arc.Wide.Uniform
public import UniqueCFT.Lattice.Report.Arc.Wide.Remote
public import UniqueCFT.Lattice.Report.Arc.Wide.Tangent
public import UniqueCFT.Lattice.Report.Arc.Wide.Moving
import NonzeroQFT.AtlasUpperCubeGeometry

/-! Group all fine displacement terms by their offset in the
coarse cell. The finite trial retains its full extra shell. For any
fixed offset the shell cutoff exhausts all cell centers. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Arc.Wide

open QFTModel.Ising3D Null Filter
open Radial (Weight Space Step)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius mem_box_iff_latticeRadius_le)
open scoped Classical TensorProduct Topology

variable {A Y : Type} [CommRing A] [Algebra ℝ A] [FiniteDimensional ℝ A]
    {B : Null.Base A} {n : ℕ} {w : Weight}

def column (a : Y) (x : Site → Y) (l : A →ₗ[ℝ] ℝ) (V : Local A Y) (i : Site) :=
  Projection.change a (coefficient l V).val i x

omit [FiniteDimensional ℝ A] in
theorem column_eq (a : Y) (x : Site → Y) (l : A →ₗ[ℝ] ℝ) (V : Local A Y) (i : Site) :
    column a x l V i = l (eval x (shiftA A Y i V) - eval (Function.update x 0 a) (shiftA A Y i V)) := by
  rw [map_sub,shiftA_eval,shiftA_eval,eval_coefficient,eval_coefficient]
  rfl

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {a : P.menu.A} (D : Step P n w a) {q : A ⊗[ℝ] Space P.menu.A} {T : Reading B n P.menu.A}
    (hu : Resampling.realPart B q ∈ D.inputs) (ht : T.Matches D q)
    (hc : Resampling.RegularEnergy w a q) (ho : Odd n)

include D hu ht hc ho

theorem uniform (x e : Site → P.menu.A) (V : Local A P.menu.A) :
    Envelope w a q T x e V :=
  uniform_of_exclusion D hu ht hc ho
    (fun l => remote (Posterior.solved D hu ht hc.compatible ho) hc.compatible ho l x e) V

theorem difference_limit (x e : Site → P.menu.A) (V : Local A P.menu.A)
    (l : A →ₗ[ℝ] ℝ) (i : Site) :
    Tendsto (fun j => l (difference w a q T j x e i V)) atTop
      (𝓝 (column a x l (Posterior.reverse w a q T V) i)) := by
  simp only [difference,shiftMean,column_eq,map_sub,
    (Posterior.solved D hu ht hc.compatible ho).shift hc ho]
  exact (limit D hu ht hc.compatible ho _ _ _ _).sub (limit D hu ht hc.compatible ho _ _ _ _)

theorem column_sum (x e : Site → P.menu.A) (V : Local A P.menu.A)
    (l : A →ₗ[ℝ] ℝ) (s : Site) (hs : s ∈ Seam.cell n 0) :
    Converges (column a x l (Posterior.reverse w a q T (shiftA A P.menu.A s V)))
      (fun j => ∑ i ∈ centers n j s,
        l (hidden w a q T j x e V (n • i + s) -
           hidden w a q T j (Function.update x 0 a) e V (n • i + s))) := by
  let F := shiftA A P.menu.A s V
  obtain ⟨b,hb,h⟩ := uniform D hu ht hc ho x e F l
  have he (j i) : difference w a q T j x e i F =
      hidden w a q T j x e V (n • i + s) -
        hidden w a q T j (Function.update x 0 a) e V (n • i + s) := by
    simp only [F,difference,shiftMean,shift_shift,hidden]
  simp_rw [← he]
  exact moving _ (centers_cover ho s hs) (difference_limit D hu ht hc ho x e F l) hb
    (fun j i hi _ => h _ _ (mem_box_iff_latticeRadius_le.mp (Finset.mem_filter.mp hi).1))

theorem hidden_sum (x e : Site → P.menu.A) (V : Local A P.menu.A) (l : A →ₗ[ℝ] ℝ) :
    Converges (column a x l (Posterior.reverse w a q T
      (∑ s ∈ Seam.cell n 0, shiftA A P.menu.A s V)))
      (fun j => l (∑ k ∈ box (size n j), (hidden w a q T j x e V k -
        hidden w a q T j (Function.update x 0 a) e V k))) := by
  let f := fun j k => l (hidden w a q T j x e V k -
    hidden w a q T j (Function.update x 0 a) e V k)
  have hh := Converges.sum (F := fun s =>
    column a x l (Posterior.reverse w a q T (shiftA A P.menu.A s V)))
    (U := fun s j => ∑ i ∈ centers n j s, f j (n • i + s))
    (Seam.cell n 0) (column_sum D hu ht hc ho x e V l)
  simp_rw [disassemble ho] at hh
  have he : column a x l (Posterior.reverse w a q T
      (∑ s ∈ Seam.cell n 0, shiftA A P.menu.A s V)) =
      fun i => ∑ s ∈ Seam.cell n 0, column a x l
        (Posterior.reverse w a q T (shiftA A P.menu.A s V)) i := by
    funext i
    simp only [column_eq,map_sum,map_sub,Finset.sum_sub_distrib]
  rw [he]
  simp only [map_sum]
  exact hh

end UniqueCFT.Report.Arc.Wide
end
