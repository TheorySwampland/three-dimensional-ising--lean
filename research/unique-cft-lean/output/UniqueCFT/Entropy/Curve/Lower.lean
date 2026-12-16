module

public import UniqueCFT.Entropy.Curve.Inset
import Mathlib.Tactic.Linarith

/-! Lower semicontinuity of the full conditional information on
bounded open windows. Only the conditioning region needs an upper
comparison. The two free regions may share their boundaries. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Curve

open PulseWord.Algebra Set Filter
open scoped ENNReal Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Ω : H} {M : Set ℂ → VonNeumannAlgebra H} {N : ℕ → ℝ} {S : Finset Site → ℝ}
    {B U V X Y : Set ℂ}

structure Windows (B U V : Set ℂ) : Prop where
  base : IsOpen B
  left : IsOpen U
  right : IsOpen V
  base_bound : Bornology.IsBounded B
  left_bound : Bornology.IsBounded U
  right_bound : Bornology.IsBounded V
  base_left : Disjoint B U
  base_right : Disjoint B V
  gap : Disjoint U V

theorem Windows.base_window (h : Windows B U V) : Window B := ⟨h.base.measurableSet,h.base_bound⟩
theorem Windows.left_window (h : Windows B U V) : Window U := ⟨h.left.measurableSet,h.left_bound⟩
theorem Windows.right_window (h : Windows B U V) : Window V := ⟨h.right.measurableSet,h.right_bound⟩

theorem Windows.symm (h : Windows B U V) : Windows B V U :=
  ⟨h.base,h.right,h.left,h.base_bound,h.right_bound,h.left_bound,
    h.base_right,h.base_left,h.gap.symm⟩

theorem Windows.inside (h : Windows B U V) (hi : closure X ⊆ V) :
    Disjoint (closure X) (closure (B ∪ U)) := by
  have hd : Disjoint V (B ∪ U) := disjoint_union_right.mpr ⟨h.base_right.symm,h.gap.symm⟩
  have hv : closure (B ∪ U) ⊆ Vᶜ :=
    closure_minimal (fun _ hz => disjoint_left.mp hd.symm hz) h.right.isClosed_compl
  exact disjoint_left.mpr fun _ hx hz => hv hz (hi hx)

def lowerLimit (S : Finset Site → ℝ) (N : ℕ → ℝ) (B U V : Set ℂ) :=
  liminf (fun n => ENNReal.ofReal (reading S (N n) B U V)) atTop

def Lower (S : Finset Site → ℝ) (N : ℕ → ℝ) (Ω : H) (M : Set ℂ → VonNeumannAlgebra H)
    (B U V : Set ℂ) : Prop :=
  charge Ω M B U V ≤ lowerLimit S N B U V

theorem lowerLimit_of_lt {x : ℝ}
    (h : ∀ y : ℝ, y < x → ∀ᶠ n in atTop, y < reading S (N n) B U V) :
    ENNReal.ofReal x ≤ lowerLimit S N B U V := by
  apply le_of_forall_lt_imp_le_of_dense
  intro z hz
  have hn := ne_top_of_lt hz
  refine le_liminf_of_le (h := ?_)
  filter_upwards [h _ ((ENNReal.lt_ofReal_iff_toReal_lt hn).mp hz)] with n he
  exact (ENNReal.ofReal_toReal hn).symm.trans_le (ENNReal.ofReal_le_ofReal he.le)

variable (h : PairTransfer S N Ω M) (hΩ : ‖Ω‖ = 1) (hm : PlanarLocal M)
    (hc : CircleCover M 1) (hs : Submodular S) (hN : ∀ n, 0 < N n)
    (hw : Windows B U V) (hb : UpperAt S N Ω M B)

include h hΩ hm hs hN hw hb

theorem PairTransfer.probe_lower (hx : IsOpen X) (hy : IsOpen Y)
    (hi : closure X ⊆ Y) (hj : closure Y ⊆ V) :
    ENNReal.ofReal (mutualInfo Ω (M X) (join (M B) (M U)) - mutualInfo Ω (M Y) (M B)) ≤
      lowerLimit S N B U V := by
  have hy' := hw.right_bound.subset (subset_closure.trans hj)
  have hx' := hy'.subset (subset_closure.trans hi)
  have hxw : Window X := ⟨hx.measurableSet,hx'⟩
  have hd := hw.inside (hi.trans (subset_closure.trans hj))
  have hf := h.finite hx hx' (hw.base.union hw.left) (hw.base_bound.union hw.left_bound) hd
  have he := hf.mutual_mono hΩ (join_le.mpr ⟨hm.isotone subset_union_left,
    hm.isotone subset_union_right⟩)
  apply lowerLimit_of_lt
  intro y he'
  obtain ⟨z,hz,hz'⟩ := exists_between (he'.trans_le (sub_le_sub he le_rfl))
  have hz₁ := h.lower hx hx' (hw.base.union hw.left) (hw.base_bound.union hw.left_bound)
    hd _ ((lt_sub_iff_add_lt).mp hz')
  have hz₂ := hb hxw hy hy' hi ((hw.inside hj).mono_right (closure_mono subset_union_left))
    (mutualInfo Ω (M Y) (M B) + (z-y)) (lt_add_of_pos_right _ (sub_pos.mpr hz))
  filter_upwards [hz₁,hz₂] with n ha hd'
  apply lt_of_lt_of_le _ (reading_mono hs (hN n) hw.base_window hw.left_window hxw
    hw.left_window hw.right_window hw.gap Subset.rfl (subset_closure.trans
      (hi.trans (subset_closure.trans hj))))
  rw [reading_pair]
  linarith only [ha,hd']

include hc

theorem PairTransfer.inside_lower (hy : IsOpen Y) (hj : closure Y ⊆ V) :
    charge Ω M B U Y ≤ lowerLimit S N B U V := by
  have hy' := hw.right_bound.subset (subset_closure.trans hj)
  have hd := hw.inside hj
  have hm' := join_le.mpr ⟨hm.isotone (subset_union_left (s := B) (t := U)),
    hm.isotone subset_union_right⟩
  have hf := (h.finite hy hy' (hw.base.union hw.left) (hw.base_bound.union hw.left_bound)
    hd).mono hΩ le_rfl hm'
  have ha := (hm.locality (hd.symm.mono subset_closure subset_closure)).mono hm' le_rfl
  rw [charge, hf.charge_eq hΩ (hm.matrix B hw.base hw.base_bound) (hm.matrix Y hy hy')
    (hm.matrix U hw.left hw.left_bound) (hm.locality hw.base_left) ha, change]
  obtain ⟨p,hp⟩ := exists_probe_exhaustion hy
  have ht := hf.tendsto_inner_left hΩ ha.symm (hp.inner hm.isotone hc hy hy' Ω)
  apply le_of_tendsto' (ENNReal.tendsto_ofReal (ht.sub_const _))
  exact fun j => h.probe_lower hΩ hm hs hN hw hb (hp.open_set j) hy (hp.inside j) hj

theorem PairTransfer.lower_at : Lower S N Ω M B U V := by
  have ha := hm.matrix B hw.base hw.base_bound
  have hu := hm.matrix U hw.left hw.left_bound
  have hv := hm.matrix V hw.right hw.right_bound
  have hl := hm.locality hw.base_left
  have hr := hm.locality hw.base_right
  have hd := hm.locality hw.gap
  obtain ⟨p,hp⟩ := exists_probe_exhaustion hw.right
  rw [Lower,charge,ha.symmetry hΩ hu hv hl hr hd]
  apply (hp.adjoin hm.isotone hc hw.right hw.right_bound Ω (M B)).charge_le hΩ
    (hl.join_left hd.symm)
  intro j
  have hj := hm.isotone (hp.subset j)
  rw [ha.symmetry hΩ (hm.matrix _ (hp.open_set j) (hw.right_bound.subset (hp.subset j)))
    hu (hr.mono le_rfl hj) hl (hd.symm.mono hj le_rfl)]
  exact h.inside_lower hΩ hm hc hs hN hw hb (hp.open_set j) (hp.inside j)

end UniqueCFT.Entropy.Sweep.Curve
end
