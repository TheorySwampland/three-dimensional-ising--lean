module

public import UniqueCFT.Entropy.Curve.Dual
public import UniqueCFT.Entropy.Curve.Conserve

/-! When each side has exact duality, the separated pair can be
measured without enlarging either side. Only one enlargement is
chosen at a time. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Curve

open PulseWord.Algebra Set Filter Metric Isolated
open scoped Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Ω : H} {M : Set ℂ → VonNeumannAlgebra H} {N : ℕ → ℝ} {S : Finset Site → ℝ}
    {U V : Set ℂ}

theorem Exact.enlarge (he : Exact M V) (v : Vacuum Ω) (hm : PlanarLocal M)
    (hg : OpenLimit M) (hf : ExteriorFinite Ω M) (hu : IsOpen U)
    (hb : Bornology.IsBounded U) (hv : Bornology.IsBounded V)
    (hd : Disjoint (closure U) (closure V)) {y : ℝ} (hy : mutualInfo Ω (M U) (M V) < y) :
    ∃ Z : Set ℂ, IsOpen Z ∧ Bornology.IsBounded Z ∧ closure V ⊆ Z ∧
      Disjoint (closure U) (closure Z) ∧ mutualInfo Ω (M U) (M Z) < y := by
  let A := (closure V)ᶜ
  have ho : IsOpen A := isClosed_closure.isOpen_compl
  have hn : A.Nonempty := Set.nonempty_compl.mpr hv.isCompact_closure.ne_univ
  have hi : closure U ⊆ A := fun _ hz => disjoint_left.mp hd hz
  obtain ⟨W,hW,hw,ha,hne,hs,ht⟩ := open_exhaustion ho hn hb.isCompact_closure hi
  have hco := hg.exterior_info hm.isotone v (hm.matrix _ hu hb) hW hw ha
    (subset_closure.trans (hs 0)) (hf _ _ hu hb (hw 0) (hne 0) (hs 0))
  rw [← he.eq hm] at hy
  obtain ⟨i,hi'⟩ := (hco.eventually_lt_const hy).exists
  have hV : closure V ⊆ (closure (W i))ᶜ := fun _ hv hw => ht i hw hv
  obtain ⟨d,hd',hl⟩ := hv.isCompact_closure.exists_thickening_subset_open
    isClosed_closure.isOpen_compl hV
  rw [thickening_closure] at hl
  let Z := thickening (d/2) V
  have hZ : closure Z ⊆ (closure (W i))ᶜ :=
    (thickening_inside hd' (half_lt_self hd') V).trans hl
  have hm' : M Z ≤ (M (W i)).commutant := hm.locality
    (disjoint_left.mpr fun _ h₁ h₂ => hZ (subset_closure h₁) (subset_closure h₂))
  exact ⟨Z,isOpen_thickening,hv.thickening,closure_subset_thickening (half_pos hd') V,
    disjoint_left.mpr fun _ h₁ h₂ => hZ h₂ (subset_closure (hs i h₁)),
    ((hf _ _ hu hb (hw i) (hne i) (hs i)).mutual_mono v.unit hm').trans_lt hi'⟩

theorem PairTransfer.limit (h : PairTransfer S N Ω M) (v : Vacuum Ω)
    (hm : PlanarLocal M) (hg : OpenLimit M) (hf : ExteriorFinite Ω M)
    (hu : IsOpen U) (hb : Bornology.IsBounded U) (hv : IsOpen V)
    (hc : Bornology.IsBounded V) (hd : Disjoint (closure U) (closure V))
    (he : Exact M U) (he' : Exact M V) :
    Converges (fun n => pairMean S (N n) U V) (ENNReal.ofReal (mutualInfo Ω (M U) (M V))) := by
  refine ⟨ENNReal.ofReal_ne_top,?_⟩
  rw [ENNReal.toReal_ofReal (mutual_nonneg v.unit _ _)]
  refine tendsto_order.mpr ⟨h.lower hu hb hv hc hd,?_⟩
  intro y hy
  rw [mutual_swap v.unit (hm.locality (hd.mono subset_closure subset_closure))] at hy
  obtain ⟨X,hx,hx',hi,hj,hk⟩ := he.enlarge v hm hg hf hv hc hb hd.symm hy
  rw [mutual_swap v.unit (hm.locality (hj.mono subset_closure subset_closure))] at hk
  exact h.upper_of_exact v hm hg hf ⟨hv.measurableSet,hc⟩ he' ⟨hu.measurableSet,hb⟩
    hx hx' hi hj.symm y hk

end UniqueCFT.Entropy.Sweep.Curve
end
