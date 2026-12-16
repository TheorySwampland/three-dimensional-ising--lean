module

public import NonGaussianQFT.Fold.Basic
public import NonGaussianQFT.Current.Expansion

/-! Griffiths comparison for arbitrary parity sources. A symmetric
full graph can hold two copies of any two half-domain insertions. -/

@[expose] public section
noncomputable section

open ConstructiveQFT.Model.Ising3D.ScalingLimit

namespace ConstructiveQFT.Model.Ising3D.ScalingLimit.RandomCurrent.Graph

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
variable (g : Graph V E)

/-- Enlarging the domain increases every normalized source weight.
No condition on the support of the source is necessary. -/
theorem sourceRatio_mono {D D' : Finset V} (h : D ⊆ D') (p : Source V) :
    g.Z D p / g.Z D 0 ≤ g.Z D' p / g.Z D' 0 := by
  have hs : g.edges D ⊆ g.edges D' := by
    intro e he
    obtain ⟨hl, hr⟩ := g.mem_edges.mp he
    exact g.mem_edges.mpr ⟨h hl, h hr⟩
  have hm := FiniteSpin.expectation_mono hs (FiniteSpin.edgeExponents g.left g.right)
    g.coupling (fun e _ => g.nonneg e) (fun x => (p x).val)
  rw [← g.Z_div_eq_expectation, ← g.Z_div_eq_expectation] at hm
  simpa only [ZMod.natCast_zmod_val] using hm

/-- The second Griffiths inequality for two arbitrary parity sources. -/
theorem source_product_le (D : Finset V) (p q : Source V) :
    g.Z D p * g.Z D q ≤ g.Z D 0 * g.Z D (p + q) := by
  have hh := FiniteSpin.numerator_mul_le (g.edges D) (FiniteSpin.edgeExponents g.left g.right)
    g.coupling (fun e _ => g.nonneg e) (fun x => (p x).val) (fun x => (q x).val)
  simp only [g.numerator_eq_Z, Pi.add_apply, Pi.zero_apply, Nat.cast_zero, Nat.cast_add,
    ZMod.natCast_zmod_val] at hh
  rw [mul_mul_mul_comm, mul_mul_mul_comm (2 ^ Fintype.card V) (g.Z D _)] at hh
  exact (mul_le_mul_iff_right₀ (by positivity)).mp hh

/-- The two independently normalized ratios are dominated by the ratio
with the combined insertion. -/
theorem sourceRatio_product_le (D : Finset V) (p q : Source V) :
    g.Z D p / g.Z D 0 * (g.Z D q / g.Z D 0) ≤ g.Z D (p + q) / g.Z D 0 := by
  rw [div_mul_div_comm, div_le_iff₀' (mul_pos (g.Z_pos D) (g.Z_pos D)),
    mul_assoc, mul_div_cancel₀ _ (g.Z_pos D).ne']
  exact g.source_product_le D p q

end ConstructiveQFT.Model.Ising3D.ScalingLimit.RandomCurrent.Graph

namespace IsingI.Wire

open RandomCurrent

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

/-- In a symmetric full domain the seam sum is invariant under exchanging
the two halves, even for a source with more than two labels. -/
theorem Z_flip (M : FoldedGraph V E) {H : Finset V} (hh : H ⊆ M.side)
    (q : Source V) (hq : SupportedIn q H) :
    M.full.Z (M.both H H) q = M.full.Z (M.both H H) (q ∘ M.flip) := by
  have h₁ := M.join H hh H hh q 0 hq (supportedIn_zero _)
  have h₂ := M.join H hh H hh 0 q (supportedIn_zero _) hq
  rw [show (0 : Source V) ∘ M.flip = 0 from rfl, add_zero] at h₁
  rw [zero_add] at h₂
  rw [FoldedGraph.both, h₁, h₂]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

/-- Transfer two independent half-domain insertions to a single full-domain
insertion, reflecting the second one before applying Griffiths positivity. -/
theorem pair_product_le (M : FoldedGraph V E) {R H : Finset V} (hr : R ⊆ H)
    (hh : H ⊆ M.side) (p q : Source V) (hp : SupportedIn p R) (hq : SupportedIn q R) :
    M.half.Z R p * M.half.Z R q ≤ (M.half.Z R 0 * M.half.Z R 0) *
      (M.full.Z (M.both H H) (p + q ∘ M.flip) / M.full.Z (M.both H H) 0) := by
  have hsub : R ⊆ M.both H H := fun _ hx => M.mem_both.mpr (.inl (.inl (hr hx)))
  have he (t : Source V) (ht : SupportedIn t R) :
      M.half.Z R t / M.half.Z R 0 ≤ M.full.Z (M.both H H) t / M.full.Z (M.both H H) 0 := by
    rw [M.inner R (hr.trans hh), M.inner R (hr.trans hh)]
    exact M.full.sourceRatio_mono hsub t
  have heq := he q hq
  rw [Z_flip M hh q (hq.mono hr)] at heq
  rw [← div_le_iff₀' (mul_pos (M.half.Z_pos R) (M.half.Z_pos R)), mul_div_mul_comm]
  exact (mul_le_mul (he p hp) heq (div_nonneg (M.half.Z_nonneg _ _) (M.half.Z_pos _).le)
    (div_nonneg (M.full.Z_nonneg _ _) (M.full.Z_pos _).le)).trans
      (M.full.sourceRatio_product_le _ _ _)

end IsingI.Wire
end
