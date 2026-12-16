module

public import UniqueCFT.Lattice.Strip.Window.Single.Coupling
public import UniqueCFT.Lattice.Strip.Window.Interior.TensorNorm
public import UniqueCFT.Lattice.Strip.Window.Word
import Mathlib.Tactic.Ring

/-! Pairing two independent finite vectors in the physical chart.
The spectator label carries precisely the two unused configurations.
Its concrete permutation is the one used by the buffer. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.StripWindow.Comparison

open Entropy Entropy.Kosaki QFTModel.Ising3D MeasureTheory Filter
open scoped RealInnerProductSpace Topology Matrix Kronecker Matrix.Norms.L2Operator

set_option synthInstance.maxSize 512

variable {p : Pair} (b : Buffer p)

def pair (u : Single.Finite p.first b.volume) (v : Single.Finite p.second b.volume) :
    FiberSpace (b.Boundary × b.Extra) (Pattern p.first × Pattern p.second) :=
  Fiber.vector fun w i => u i.1 (b.exterior w).1 * v i.2 (b.exterior w).2

theorem act_pair (X : Matrix (Pattern p.first) (Pattern p.first) ℝ)
    (Y : Matrix (Pattern p.second) (Pattern p.second) ℝ)
    (u : Single.Finite p.first b.volume) (v : Single.Finite p.second b.volume) :
    Fiber.act _ (X ⊗ₖ Y) (pair b u v) =
      pair b (Fiber.actExterior _ X u) (Fiber.actExterior _ Y v) := by
  apply PiLp.ext
  intro w
  apply PiLp.ext
  rintro ⟨i,j⟩
  change ∑ z : Pattern p.first × Pattern p.second,
    (X ⊗ₖ Y) (i,j) z * (u z.1 (b.exterior w).1 * v z.2 (b.exterior w).2) =
    (Fiber.actExterior _ X u i (b.exterior w).1) * (Fiber.actExterior _ Y v j (b.exterior w).2)
  rw [Fiber.actExterior_apply, Fiber.actExterior_apply, Fintype.sum_prod_type,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun i' _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j' _ => by rw [Matrix.kronecker_apply]; ring

theorem norm_le_exterior {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [Nonempty J]
    (X : Matrix I I ℝ) : ‖X‖ ≤ ‖Fiber.actExterior J X‖ := by
  refine (norm_le_fiber (W := J) X).trans ?_
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro v
  obtain ⟨w,rfl⟩ := (Fiber.exchange I J).surjective v
  rw [← Fiber.exchange_actExterior,LinearIsometryEquiv.norm_map,LinearIsometryEquiv.norm_map]
  exact ContinuousLinearMap.le_opNorm _ _

private theorem single_mass (ν : CriticalState) {S V : Finset PlaneSite} (hs : S ⊆ V)
    (z : Pattern V) :
    Single.vacuum ν hs ((Mutual.subsetSplit hs) z).1 ((Mutual.subsetSplit hs) z).2 ^ 2 =
      Entropy.weight (planeLaw ν) z := by
  simp only [Single.vacuum, Fiber.vector, PiLp.toLp_apply, Prod.mk.eta,
    Equiv.symm_apply_apply, Real.sq_sqrt (weight_nonneg _ _)]

theorem vacuum_factor (ν : CriticalState) (x y : Pattern b.volume) :
    let hs := Finset.subset_union_left.trans b.contain
    let ht := Finset.subset_union_right.trans b.contain
    let c := (b.chart ν).e.symm (x,y)
    (b.model ν).vacuum c.1 c.2 =
      Single.vacuum ν hs ((Mutual.subsetSplit hs) x).1 ((Mutual.subsetSplit hs) x).2 *
      Single.vacuum ν ht ((Mutual.subsetSplit ht) y).1 ((Mutual.subsetSplit ht) y).2 := by
  apply (sq_eq_sq₀ (b.vacuum_pos ν _ _).le
    (mul_nonneg (Single.vacuum_pos ν _ _ _).le (Single.vacuum_pos ν _ _ _).le)).mp
  rw [mul_pow, single_mass, single_mass]
  exact b.vacuum_mass ν x y

theorem read_pair (ν : CriticalState) (x y : PlaneSite → Bool)
    (u : Single.Finite p.first b.volume) (v : Single.Finite p.second b.volume) :
    (b.chart ν).read (pair b u v) (readPattern b.volume x) (readPattern b.volume y) =
      (Single.chart ν (Finset.subset_union_left.trans b.contain)).read u (readPattern b.volume x) () *
      (Single.chart ν (Finset.subset_union_right.trans b.contain)).read v (readPattern b.volume y) () := by
  simp only [VacuumChart.read]
  rw [vacuum_factor, pair, Fiber.vector, PiLp.toLp_apply,
    PiLp.toLp_apply, b.exterior_read, b.windows_read, div_mul_div_comm]
  rfl

end UniqueCFT.StripWindow.Comparison
end

