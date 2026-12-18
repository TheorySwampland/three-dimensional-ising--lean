module

public import StressTensor.Sampling
public import UniqueCFT.Conformal.Kelvin.Test

/-! A translation moves one selected insertion to distance t below the
inversion pole. Its inverted time is −1/t, while all other inverted
positions stay bounded. A common time shift by 1/(2t) then isolates
the selected insertion on the negative side of the reflection plane. -/

@[expose] public section
noncomputable section
namespace StressTensor.Conservation

open Filter QFTInfra.Foundation
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open UniqueCFT (radius_sq_eq_dotProduct)
open UniqueCFT.Kelvin (inv inv_smooth inv_bijective)
open scoped Topology

variable {k m : ℕ} {x : Point 2} {p : Config 2 k} {q : Config 2 m}

theorem head_separated_iff :
    IsSeparated (Fin.cons x p) q ↔
      IsSeparated p q ∧ (∀ i, p i ≠ x) ∧ ∀ j, q j ≠ x := by
  rw [separated_iff, separated_iff, Fin.cons_injective_iff]
  constructor
  · rintro ⟨⟨hx, hp⟩, hq, hpq⟩
    exact ⟨⟨hp, hq, fun i j => by simpa using hpq i.succ j⟩,
      fun i hi => hx ⟨i, hi⟩, fun j => by simpa using (hpq 0 j).symm⟩
  · rintro ⟨⟨hp, hq, hpq⟩, hx, hy⟩
    refine ⟨⟨fun ⟨i, hi⟩ => hx i hi, hp⟩, hq, ?_⟩
    intro i j
    cases i using Fin.cases with
    | zero => simpa using (hy j).symm
    | succ d => simpa using hpq d j

theorem head_eventually (h : IsSeparated (Fin.cons x p) q) :
    ∀ᶠ u in 𝓝 x, IsSeparated (Fin.cons u p) q := by
  obtain ⟨hsep, hp, hq⟩ := head_separated_iff.mp h
  filter_upwards [eventually_all.mpr fun i => eventually_ne_nhds (hp i).symm,
    eventually_all.mpr fun j => eventually_ne_nhds (hq j).symm] with u hu hv
  exact head_separated_iff.mpr ⟨hsep, fun i => (hu i).symm, fun j => (hv j).symm⟩

theorem head_map (h : IsSeparated (Fin.cons x p) q) {f : Point 2 → Point 2}
    (hf : Function.Injective f) :
    IsSeparated (Fin.cons (f x) (fun i => f (p i))) (fun j => f (q j)) := by
  obtain ⟨hsep, hx, hy⟩ := head_separated_iff.mp h
  obtain ⟨hp, hq, hpq⟩ := separated_iff.mp hsep
  exact head_separated_iff.mpr ⟨separated_iff.mpr ⟨hf.comp hp, hf.comp hq,
    fun i j => hf.ne (hpq i j)⟩, fun i => hf.ne (hx i), fun j => hf.ne (hy j)⟩

theorem head_translate (h : IsSeparated (Fin.cons x p) q) (a : Point 2) :
    IsSeparated (Fin.cons (x + a) (fun i => p i + a)) (fun j => q j + a) :=
  head_map h (f := (· + a)) (fun _ _ he => add_right_cancel he)

theorem head_invert (h : IsSeparated (Fin.cons x p) q) :
    IsSeparated (Fin.cons (inv x) (fun i => inv (p i))) (fun j => inv (q j)) :=
  head_map h inv_bijective.1

private def move (x : Point 2) (t : ℝ) : Point 2 := Pi.single 0 (-t) - x

private def recenter (t : ℝ) : Point 2 := Pi.single 0 (t⁻¹ / 2)

private theorem selected (x : Point 2) {t : ℝ} (ht : 0 < t) :
    x + move x t ≠ 0 ∧ (inv (x + move x t) + recenter t) 0 < 0 := by
  rw [move, add_sub_cancel]
  constructor
  · intro he
    have := congrFun he 0
    simp [ht.ne'] at this
  · simp only [Pi.add_apply, inv, radius_sq_eq_dotProduct, single_dotProduct,
      Pi.single_eq_same, Pi.smul_apply, smul_eq_mul, recenter]
    field_simp
    linarith

private theorem other {y : Point 2} (hy : y ≠ x) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), y + move x t ≠ 0 ∧ 0 < (inv (y + move x t) + recenter t) 0 := by
  have hs : Continuous (fun t : ℝ => (Pi.single 0 (-t) : Point 2)) := by
    refine continuous_pi fun i => ?_
    by_cases hi : i = 0
    · simp [hi]; exact continuous_id.neg
    · simp [hi]; exact continuous_const
  have hs' : Continuous (fun t : ℝ => y + move x t) :=
    continuous_const.add (hs.sub continuous_const)
  have h0 : y + move x 0 = y - x := by simp [move, sub_eq_add_neg]
  have ht : Tendsto (fun t => y + move x t) (𝓝[>] 0) (𝓝 (y - x)) :=
    h0 ▸ hs'.continuousAt.continuousWithinAt
  have hv := (inv_smooth (sub_ne_zero.mpr hy)).continuousAt.tendsto.comp ht
  have htime := (tendsto_pi_nhds.mp hv 0)
  have hz : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hm := (hz.mul htime).add_const (1 / 2 : ℝ)
  rw [zero_mul, zero_add] at hm
  filter_upwards [self_mem_nhdsWithin, ht.eventually_ne (sub_ne_zero.mpr hy),
    hm.eventually_const_lt (by norm_num : (0 : ℝ) < 1 / 2)] with t hpos hne hprod
  have htp : 0 < t := hpos
  refine ⟨hne, (mul_pos_iff_of_pos_left htp).mp ?_⟩
  rw [Pi.add_apply, recenter, Pi.single_eq_same, mul_add, ← mul_div_assoc,
    mul_inv_cancel₀ htp.ne']
  exact hprod

/-- Simultaneously avoid the inversion pole and isolate the head by a
strict time gap. Either tail is allowed to be empty. -/
theorem isolate (h : IsSeparated (Fin.cons x p) q) :
    ∃ a b : Point 2,
      (x + a ≠ 0) ∧ (∀ i, p i + a ≠ 0) ∧ (∀ j, q j + a ≠ 0) ∧
      (inv (x + a) + b) 0 < 0 ∧ (∀ i, 0 < (inv (p i + a) + b) 0) ∧
      (∀ j, 0 < (inv (q j + a) + b) 0) := by
  obtain ⟨_, hp, hq⟩ := head_separated_iff.mp h
  obtain ⟨t, ht, hpt, hqt⟩ := ((show ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t from self_mem_nhdsWithin).and
    ((eventually_all.mpr fun i => other (hp i)).and
      (eventually_all.mpr fun j => other (hq j)))).exists
  exact ⟨move x t, recenter t, (selected x ht).1, fun i => (hpt i).1, fun j => (hqt j).1,
    (selected x ht).2, fun i => (hpt i).2, fun j => (hqt j).2⟩

/-- The same pole and final translation work throughout a neighborhood of
the first insertion. This allows differentiation without moving any of
the other insertions or letting the pole depend on the new head. -/
theorem isolate_locally (h : IsSeparated (Fin.cons x p) q) :
    ∃ a b : Point 2, (∀ i, p i + a ≠ 0) ∧ (∀ j, q j + a ≠ 0) ∧
      (∀ i, 0 < (inv (p i + a) + b) 0) ∧ (∀ j, 0 < (inv (q j + a) + b) 0) ∧
      ∀ᶠ u in 𝓝 x, IsSeparated (Fin.cons u p) q ∧ u + a ≠ 0 ∧
        (inv (u + a) + b) 0 < 0 ∧
        IsSeparated (Fin.cons (inv (u + a) + b) (fun i => inv (p i + a) + b))
          (fun j => inv (q j + a) + b) := by
  obtain ⟨a, b, hx, hp, hq, hneg, hp', hq'⟩ := isolate h
  have hshift : Tendsto (fun u : Point 2 => u + a) (𝓝 x) (𝓝 (x + a)) :=
    (continuous_id.add continuous_const).tendsto x
  have hm := ((inv_smooth hx).continuousAt.tendsto.comp hshift).add_const b
  refine ⟨a, b, hp, hq, hp', hq', ?_⟩
  filter_upwards [head_eventually h, hshift.eventually_ne hx,
    (tendsto_pi_nhds.mp hm 0).eventually_lt_const hneg] with u hsep hne htime
  exact ⟨hsep, hne, htime, head_translate (head_invert (head_translate hsep a)) b⟩

end StressTensor.Conservation
end
