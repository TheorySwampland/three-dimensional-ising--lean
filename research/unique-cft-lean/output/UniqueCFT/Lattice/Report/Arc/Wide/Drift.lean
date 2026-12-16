module

public import UniqueCFT.Lattice.Report.Arc.Wide.Local
import NonzeroQFT.AtlasUpperCubeGeometry

/-! The posterior mean of a one-letter likelihood ratio has a rapid
modulus in the exterior at every real coordinate. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Arc.Wide

open QFTModel.Ising3D Null Radial Instrument
open ConstructiveQFT.Model.Ising3D.ScalingLimit (mem_box_iff_latticeRadius_le latticeRadius_eq_zero)
open scoped Classical TensorProduct

variable {I Y A : Type} [Fintype Y] [CommRing A] [Algebra ℝ A]
    [FiniteDimensional ℝ A] {B : Null.Base A} {n : ℕ}
    {w : Weight} {a : Y} {q : A ⊗[ℝ] Space Y} {T : Reading B n Y}

omit [FiniteDimensional ℝ A] in
private theorem odds_coordinate (T : Reading B n Y) (b c : Y) (l : A →ₗ[ℝ] ℝ) :
    Reads (box (Posterior.size n 0)) (fun y => l (Posterior.odds T 0 b c y)) := by
  have hz : (0:Site) ∈ box 0 :=
    mem_box_iff_latticeRadius_le.mpr (latticeRadius_eq_zero.mpr rfl).le
  exact fun x y h => congrArg l (Posterior.odds_reads T 0 b c x y
    (fun i hi => h i (Posterior.cell_in hi hz)))

omit [FiniteDimensional ℝ A] in
theorem odds_small (T : Reading B n Y) (b c : Y) (j : I → ℕ) (y : I → (Site → Y)) :
    Small j (fun _ => 0) (fun s => Posterior.odds T 0 b c (y s)) := by
  have : Nonempty Y := ⟨b⟩
  intro l
  obtain ⟨C,hC⟩ := (odds_coordinate T b c l).boxBound Radial.standard
  refine ⟨0,fun p => ⟨C,hC.nonneg,fun s => ?_⟩⟩
  simpa only [Nat.cast_zero,add_zero,one_pow,one_mul,pow_zero,mul_one] using
    (show (1+((0:ℕ):ℝ))^p * |l (Posterior.odds T 0 b c (y s))| ≤ C*(1+(j s:ℝ))^0 by
      simpa using hC.size (y s))

def drift (w : Weight) (a : Y) (q : A ⊗[ℝ] Space Y) (T : Reading B n Y)
    (x e : Site → Y) (m : ℕ) (y : Site → Y) :=
  Posterior.expect w a q T m x y (Posterior.odds T 0 (x 0) a) -
    Posterior.expect w a q T m x e (Posterior.odds T 0 (x 0) a)

theorem drift_small (h : Posterior.Solved w a q T) (x e : Site → Y)
    (j m : I → ℕ) (y : I → (Site → Y)) :
    Small j m (fun s => drift w a q T x e (m s) (y s)) := by
  intro l
  let b := Module.finBasis ℝ A
  let f := fun i t => b.coord i (Posterior.odds T 0 (x 0) a t)
  let L := fun i => l.comp (LinearMap.mulRight ℝ (b i))
  have hd (k : ℕ) (t : Site → Y) :
      l (Posterior.expect w a q T k x t (Posterior.odds T 0 (x 0) a)) =
      ∑ i, Posterior.row w a q T (L i) k x t (f i) := by
    rw [Posterior.expect,map_sum]
    simp only [Posterior.row_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ => ?_
    let v := Posterior.odds T 0 (x 0) a (overwrite (box (Posterior.size n k)) t z)
    change l (Posterior.mass w a q T k x t z * v) = _
    conv_lhs => rw [← b.sum_repr v]
    rw [Finset.mul_sum,map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [mul_smul_comm,map_smul,smul_eq_mul,mul_comm]; rfl
  simp only [drift,map_sub,hd,←Finset.sum_sub_distrib]
  refine Decays.sum _ (u := fun i s => Posterior.row w a q T (L i) (m s) x (y s) (f i) -
    Posterior.row w a q T (L i) (m s) x e (f i)) fun i => ?_
  refine ⟨0,fun p => ?_⟩
  obtain ⟨C,hC,hc⟩ := local_gap h x (odds_coordinate T (x 0) a (b.coord i)) (L i) p
  exact ⟨C,hC,fun s => by rw [pow_zero,mul_one]; exact hc (m s) (y s) e⟩

end UniqueCFT.Report.Arc.Wide
end
