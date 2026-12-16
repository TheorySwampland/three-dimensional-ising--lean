module

public import UniqueCFT.Conformal.FiniteChain.Extension
public import UniqueCFT.Entropy.FiniteChain.Average
public import UniqueCFT.Entropy.FiniteChain.PanelTrace

/-! The forward matrix units on the standard corner. The modular flow
fixes each diagonal copy of the averaged factor. Its translate of the
second forward matrix unit thus intertwines the two copies. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.PulseWord.Algebra.FiniteChain.Panel

open UniqueCFT.Modular
open scoped InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {r : Panel H} {N B : VonNeumannAlgebra H} {n : ℕ} {f : Chart B n}
    (c : Corner (r.algebra N) r.vacuum)

/-- The matrix unit on the support of the diagonal state. -/
abbrev edge (i j : Fin 3) := c.compress (r.block i j 1)

/-- The compressed copy of an observable in one diagonal block. -/
abbrev copy (i : Fin 3) (X : H →L[ℂ] H) := c.compress (r.block i i X)

/-- The moving edge, starting in row one and ending in row two. -/
def moving (t : ℝ) := flow c.cyclic c.dual t (edge c 2 1)

theorem edge_val {i j : Fin 3} (h : (r.row j).support ≤ (r.row i).support) :
    (edge c i j c.point).val = r.block i j 1 r.vacuum :=
  c.compress_val (r.block_mem i j (one_mem N)) (r.unit_orbit N h) c.point

theorem moving_mem (t : ℝ) : moving c t ∈ c.algebra :=
  flow_mem c.cyclic c.dual (c.mem (r.block_mem 2 1 (one_mem N))) t

theorem edge_prod {i j k : Fin 3} (h : (r.row k).support ≤ (r.row j).support) :
    edge c i j * edge c j k = edge c i k := by
  rw [edge, edge, c.compress_prod _ (r.block_mem _ _ (one_mem N)) (r.unit_orbit N h),
    r.block_mul, ite_eq_left rfl, one_mul]

theorem moving_motion (h : (r.row 0).support ≤ (r.row 1).support) (t : ℝ) :
    moving c t (motion (standard c.cyclic c.dual) t (edge c 1 0 c.point)) =
      motion (standard c.cyclic c.dual) t (edge c 2 0 c.point) := by
  rw [← flow_apply c.cyclic c.dual, moving, ← mul_apply_eq_comp, ← map_mul,
    edge_prod c h, flow_apply c.cyclic c.dual]

private theorem star_flow {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] {M : VonNeumannAlgebra E} {Ω : E}
    (h : UniqueCFT.Modular.Cyclic M Ω) (h' : UniqueCFT.Modular.Cyclic M.commutant Ω)
    (t : ℝ) (X : E →L[ℂ] E) : star (flow h h' t X) = flow h h' t (star X) :=
  (map_star (flow h h' t) X).symm

theorem moving_isometry (h₀ : (r.row 0).support ≤ (r.row 1).support)
    (h : (r.row 1).support ≤ (r.row 2).support) (t : ℝ) :
    star (moving c t) (moving c t (edge c 1 0 c.point)) = edge c 1 0 c.point := by
  have hs : star (edge c 2 1) = edge c 1 2 := by
    rw [edge, c.star_compress, r.block_star, star_one]
  have he : Central (r.algebra N) r.vacuum (r.block 1 1 1) :=
    r.block_central N 1 (fun _ _ => by rw [one_mul, mul_one])
  have hf : flow c.cyclic c.dual t (edge c 1 1) = edge c 1 1 :=
    c.fixed (r.block_mem _ _ (one_mem N)) he t
  rw [moving, ← mul_apply_eq_comp, star_flow, ← map_mul, hs, edge_prod c h, hf]
  rw [← mul_apply_eq_comp, edge_prod c h₀]

namespace Averaged

variable (a : Averaged r N f)
include a

theorem copy_val {i : Fin 3} (hi : i = 1 ∨ i = 2) (j k : Fin n) (v : c.K) :
    (copy c i (f.unit j k) v).val = r.block i i (f.unit j k) v.val :=
  c.compress_val (r.block_mem i i (a.sub (f.unit_mem j k)))
    (r.block_orbit N (a.stable i hi j k)) v

theorem copy_fixed {i : Fin 3} (hi : i = 1 ∨ i = 2) (j k : Fin n) (t : ℝ) :
    flow c.cyclic c.dual t (copy c i (f.unit j k)) = copy c i (f.unit j k) := by
  apply c.fixed (r.block_mem _ _ (a.sub (f.unit_mem _ _)))
  apply r.block_central
  intro X _
  have hm : ∃ ρ, (r.row i).form = f.average ρ := by
    rcases hi with rfl | rfl
    · exact ⟨_, a.mean⟩
    · exact a.last
  obtain ⟨ρ, he⟩ := hm
  rw [he, f.average_cycle ρ (f.unit_mem j k)]

theorem intertwine (j k : Fin n) (t : ℝ) :
    moving c t * copy c 1 (f.unit j k) = copy c 2 (f.unit j k) * moving c t := by
  have he : edge c 2 1 * copy c 1 (f.unit j k) = copy c 2 (f.unit j k) * edge c 2 1 := by
    rw [edge, copy, copy, c.compress_prod _ (r.block_mem _ _ (a.sub (f.unit_mem _ _)))
      (r.block_orbit N (a.stable 1 (Or.inl rfl) j k)), c.compress_prod _
      (r.block_mem _ _ (one_mem N)) (r.unit_orbit N a.second),
      r.block_mul, r.block_mul, ite_eq_left rfl, ite_eq_left rfl, one_mul, mul_one]
  rw [moving, ← a.copy_fixed c (i := 1) (Or.inl rfl) j k t,
    ← a.copy_fixed c (i := 2) (Or.inr rfl) j k t, ← map_mul, ← map_mul, he]

end Averaged
end UniqueCFT.Entropy.PulseWord.Algebra.FiniteChain.Panel
end
