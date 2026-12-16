module

public import UniqueCFT.Entropy.Curve.Lower

/-! A second source of upper comparisons is exact duality at the
conditioning region. The external observation is exhausted from within.
No duality is required at either free region or at the joined region. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Curve

open PulseWord.Algebra Set Filter Metric Isolated
open scoped Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Ω : H} {M : Set ℂ → VonNeumannAlgebra H} {N : ℕ → ℝ} {S : Finset Site → ℝ}
    {B U V : Set ℂ}

def Exact (M : Set ℂ → VonNeumannAlgebra H) (B : Set ℂ) : Prop :=
  (M (closure B)ᶜ).commutant ≤ M B

theorem Exact.eq (h : Exact M B) (hm : PlanarLocal M) :
    (M (closure B)ᶜ).commutant = M B :=
  le_antisymm h (hm.locality (disjoint_left.mpr fun _ hb ho => ho (subset_closure hb)))

theorem PairTransfer.upper_of_exact (h : PairTransfer S N Ω M) (v : Vacuum Ω)
    (hm : PlanarLocal M) (hg : OpenLimit M) (hf : ExteriorFinite Ω M)
    (hb : Window B) (he : Exact M B) : UpperAt S N Ω M B := by
  intro X Y hx hy hy' hxy hd y hz
  let A := (closure B)ᶜ
  have ho : IsOpen A := isClosed_closure.isOpen_compl
  have hn : A.Nonempty := Set.nonempty_compl.mpr hb.bounded.isCompact_closure.ne_univ
  have hi : closure Y ⊆ A := fun _ hz => disjoint_left.mp hd hz
  obtain ⟨U,hU,hu,ha,hne,hs,ht⟩ := open_exhaustion ho hn hy'.isCompact_closure hi
  have hco := hg.exterior_info hm.isotone v (hm.matrix _ hy hy') hU hu ha
    (subset_closure.trans (hs 0)) (hf _ _ hy hy' (hu 0) (hne 0) (hs 0))
  rw [← he.eq hm] at hz
  obtain ⟨i,hi'⟩ := (hco.eventually_lt_const hz).exists
  have hB : closure B ⊆ (closure (U i))ᶜ := fun _ hb hu => ht i hu hb
  obtain ⟨d,hd',hl⟩ := hb.bounded.isCompact_closure.exists_thickening_subset_open
    isClosed_closure.isOpen_compl hB
  rw [thickening_closure] at hl
  let Z := thickening (d/2) B
  have hZ : closure Z ⊆ (closure (U i))ᶜ :=
    (thickening_inside hd' (half_lt_self hd') B).trans hl
  have hD : Disjoint (closure Y) (closure Z) :=
    disjoint_left.mpr fun _ h₁ h₂ => hZ h₂ (subset_closure (hs i h₁))
  have hm' : M Z ≤ (M (U i)).commutant := hm.locality
    (disjoint_left.mpr fun _ h₁ h₂ => hZ (subset_closure h₁) (subset_closure h₂))
  exact h.upper hx hb hy hy' isOpen_thickening hb.bounded.thickening hxy
    (closure_subset_thickening (half_pos hd') B) hD y
    (((hf _ _ hy hy' (hu i) (hne i) (hs i)).mutual_mono v.unit hm').trans_lt hi')

end UniqueCFT.Entropy.Sweep.Curve
end
