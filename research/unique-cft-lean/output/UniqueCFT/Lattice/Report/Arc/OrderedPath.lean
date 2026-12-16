module

public import UniqueCFT.Lattice.Report.Arc.RapidPath
public import UniqueCFT.Lattice.Report.Arc.Primitive

/-! Lexicographic telescoping for a rapid reading. An exponential
modulus is unnecessary once the ordered origin sum is known. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Arc.Path

open QFTModel.Ising3D Null Projection Filter
open scoped Classical Topology

variable {Y : Type} (F : ↥(localized Y)) (a : Y)

theorem table_limit (x : Site → Y) (u : ℕ → Site → Y)
    (hu : ∀ m, ∀ i ∈ box m, u m i = x i) :
    Tendsto (fun m => F.val (u m)) atTop (𝓝 (F.val x)) := by
  have ht : Tendsto (fun m : ℕ => 1+(m:ℝ)) atTop atTop :=
    tendsto_atTop_mono (fun _ => le_add_of_nonneg_left zero_le_one) tendsto_natCast_atTop_atTop
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun _ => dist_nonneg) ?_
    (tendsto_const_nhds.div_atTop ht (a := Null.gauge 1 F))
  intro m
  rw [Real.dist_eq,le_div_iff₀' (by positivity)]
  simpa only [pow_one] using gauge_gap 1 F (hu m)

theorem ordered_sum (x : Site → Y) :
    HasSum (fun j => orderedChange a F.val j x) (F.val x - F.val (fun _ => a)) := by
  let u (m : ℕ) (k : Site) := if k ∈ box m then x k else a
  have he (m) (k) (hk : k ∈ box m) : u m k = x k := ite_eq_left hk
  have hz (m) (k) (hk : k ∉ box m) : u m k = a := ite_eq_right hk
  have hp (j : Site) : Tendsto (fun m => orderedChange a F.val j (u m)) atTop
      (𝓝 (orderedChange a F.val j x)) :=
    table_limit (changeLocal F a j) x u he
  have hb := tail_summable.mul_left (size F 5)
  have hg (j : Site) (y : Site → Y) :
      ‖orderedChange a F.val j y‖ ≤ size F 5 * tail j :=
    (Real.norm_eq_abs _).trans_le (majorize j (change_size F a 5 j y))
  have hs : Summable (fun j => orderedChange a F.val j x) :=
    Summable.of_norm_bounded hb (fun j => hg j x)
  have hu := tendsto_tsum_of_dominated_convergence
    (f := fun m j => orderedChange a F.val j (u m)) hb hp
    (.of_forall fun m j => hg j (u m))
  have hv (m) : ∑' j, orderedChange a F.val j (u m) = F.val (u m) - F.val (fun _ => a) :=
    (tsum_eq_sum (s := box m) (fun j hj => orderedChange_default a F.val j _ (hz m j hj))).trans
      (orderedChange_finite a F.val _ _ (hz m))
  exact (tendsto_nhds_unique hu (((table_limit F x u he).sub_const _).congr
    fun m => (hv m).symm)) ▸ hs.hasSum

theorem rapid_gap (x : Site → Y)
    (h : HasSum (fun j => (orderedChange a F.val j ∘ shift (-j)) x) 0) :
    F.val x - F.val (fun _ => a) =
      ∑ i, (primitive a F.val i (shift (axis i) x) - primitive a F.val i x) := by
  have hs (i : Fin 3) :
      HasSum (fun j => term a F.val i j (shift (axis i) x) - term a F.val i j x)
        (primitive a F.val i (shift (axis i) x) - primitive a F.val i x) :=
    (path_summable F a i _).hasSum.sub (path_summable F a i _).hasSum
  have hu := (ordered_sum F a x).sub h
  rw [sub_zero] at hu
  refine hu.unique ?_
  have hh (j) : orderedChange a F.val j x - (orderedChange a F.val j ∘ shift (-j)) x =
      ∑ i, (term a F.val i j (shift (axis i) x) - term a F.val i j x) :=
    (complete j (orderedChange a F.val j) x).symm
  simp only [hh,Fin.sum_univ_three]
  exact ((hs 0).add (hs 1)).add (hs 2)

theorem rapid_primitive
    (h : ∀ x, HasSum (fun j => (orderedChange a F.val j ∘ shift (-j)) x) 0) :
    ∃ Z : Fin 3 → ↥(localized Y), F - F.val (fun _ => a) • one Y =
      ∑ i, (shiftMap Y (axis i) (Z i) - Z i) := by
  let Z (i : Fin 3) : ↥(localized Y) := ⟨primitive a F.val i,path_localized F a i⟩
  refine ⟨Z,Subtype.ext (funext fun x => ?_)⟩
  rw [Submodule.coe_sub,Submodule.coe_smul,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,
    show (one Y).val x = 1 from rfl,mul_one,Submodule.coe_sum,Finset.sum_apply]
  exact rapid_gap F a x (h x)

end UniqueCFT.Report.Arc.Path
end
