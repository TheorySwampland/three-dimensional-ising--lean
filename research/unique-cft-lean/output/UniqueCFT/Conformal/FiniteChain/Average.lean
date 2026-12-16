module

public import UniqueCFT.Conformal.FiniteChain.Block

/-! The matrix coefficient of the moving edge can be evaluated using
either of the first two sample families. First pass finite averaging to
the compressed algebra, then use the centralizer to collapse the sum. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.PulseWord.Algebra.FiniteChain.Panel.Averaged

open UniqueCFT.Modular
open scoped InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {r : Panel H} {N B : VonNeumannAlgebra H} {n : ℕ} {f : Chart B n}
    (c : Corner (r.algebra N) r.vacuum) (a : Averaged r N f)

include a

theorem copy_edge_val {i : Fin 3} (hi : i = 1 ∨ i = 2) (j k : Fin n) :
    (copy c i (f.unit j k) (edge c i 0 c.point)).val =
      r.block i 0 (f.unit j k) r.vacuum := by
  have hs : (r.row 0).support ≤ (r.row i).support := by
    rcases hi with rfl | rfl
    · exact a.first
    · exact a.first.trans a.second
  rw [a.copy_val c hi, edge_val c hs, ← mul_apply_eq_comp,
    block_mul, ite_eq_left rfl, mul_one]

/-- A finite average of coefficients, valid for every operator of the corner. -/
theorem average {Y} (hy : Y ∈ c.algebra) :
    ⟪edge c 2 1 c.point, Y c.point⟫_ℂ =
      (n : ℂ)⁻¹ * ∑ i, ∑ j, ⟪copy c 2 (f.unit j i) (edge c 2 0 c.point),
        Y (copy c 1 (f.unit j i) (edge c 1 0 c.point))⟫_ℂ := by
  let v : Option (Fin n × Fin n) → c.K
    | none => c.point
    | some p => copy c 1 (f.unit p.2 p.1) (edge c 1 0 c.point)
  let D : Set (Option (Fin n × Fin n) → c.K) := {w |
    ⟪edge c 2 1 c.point, w none⟫_ℂ =
      (n : ℂ)⁻¹ * ∑ i, ∑ j, ⟪copy c 2 (f.unit j i) (edge c 2 0 c.point), w (some (i,j))⟫_ℂ}
  have hd : IsClosed D := isClosed_eq (by fun_prop) (by fun_prop)
  apply c.transfer v hd _ hy
  intro X hx
  change ⟪edge c 2 1 c.point, c.compress X c.point⟫_ℂ =
    (n : ℂ)⁻¹ * ∑ i, ∑ j, ⟪copy c 2 (f.unit j i) (edge c 2 0 c.point),
      c.compress X (copy c 1 (f.unit j i) (edge c 1 0 c.point))⟫_ℂ
  simp only [c.inner_compress, edge_val c a.second,
    a.copy_edge_val c (i := 1) (Or.inl rfl), a.copy_edge_val c (i := 2) (Or.inr rfl)]
  exact r.block_average N f a.mean X hx

private theorem copy_product (i j : Fin n) :
    star (copy c 2 (f.unit j i)) * copy c 2 (f.unit j i) = copy c 2 (f.unit i i) := by
  rw [copy, c.star_compress, block_star, f.unit_star, c.compress_prod _
    (r.block_mem _ _ (a.sub (f.unit_mem j i))) (r.block_orbit N (a.stable 2 (Or.inr rfl) j i)),
    block_mul, ite_eq_left rfl, f.unit_mul, ite_eq_left rfl]

private theorem coefficient (i j : Fin n) (t : ℝ) :
    ⟪copy c 2 (f.unit j i) (edge c 2 0 c.point),
      moving c t (copy c 1 (f.unit j i) (edge c 1 0 c.point))⟫_ℂ =
        ⟪copy c 2 (f.unit i i) (edge c 2 0 c.point), moving c t (edge c 1 0 c.point)⟫_ℂ := by
  let T := copy c 2 (f.unit j i)
  have he (u v : c.K) : ⟪T u, T v⟫_ℂ = ⟪(star T * T) u, v⟫_ℂ := by
    rw [mul_apply_eq_comp, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]
  rw [← mul_apply_eq_comp (moving c t), a.intertwine c, mul_apply_eq_comp, he,
    show star T * T = _ from a.copy_product c i j]

private theorem sum_copy :
    ∑ i, copy c 2 (f.unit i i) (edge c 2 0 c.point) = edge c 2 0 c.point := by
  apply Subtype.ext
  rw [Submodule.coe_sum, edge_val c (a.first.trans a.second)]
  change ∑ i, (copy c 2 (f.unit i i) (edge c 2 0 c.point)).val = _
  simp only [a.copy_edge_val c (i := 2) (Or.inr rfl), block_apply, ← map_sum]
  congr 1
  apply WithLp.ofLp_injective 2
  funext k
  rw [WithLp.ofLp_sum, Finset.sum_apply]
  change ∑ i, f.unit i i (r.vacuum 0 k) = _
  rw [← sum_apply, f.sum_diag]
  rfl

/-- Averaging a moving edge leaves its coefficient unchanged. -/
theorem moving_inner (t : ℝ) :
    ⟪edge c 2 0 c.point, moving c t (edge c 1 0 c.point)⟫_ℂ =
      ⟪edge c 2 1 c.point,
        motion (standard c.cyclic c.dual) t (edge c 2 1 c.point)⟫_ℂ := by
  have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr a.size
  rw [← flow_apply c.cyclic c.dual]
  change _ = ⟪edge c 2 1 c.point, moving c t c.point⟫_ℂ
  rw [a.average c (moving_mem c t)]
  simp only [a.coefficient c, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← Finset.mul_sum, inv_mul_cancel_left₀ hn, ← sum_inner, a.sum_copy c]

end UniqueCFT.Entropy.PulseWord.Algebra.FiniteChain.Panel.Averaged
end
