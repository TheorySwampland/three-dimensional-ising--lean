module

public import UniqueCFT.Analysis.Rigidity.Chain.TariffSplit
public import UniqueCFT.Analysis.Rigidity.Chain.TariffMax

/-! Choose a shortest length admitting positive profit, then maximize
profit at this fixed length. Every edge of the maximizer is essential. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Chain.Tariff

open Set Finset

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set E} {v : E → ℝ} {ω : Form E} {β ε : ℝ} {n : ℕ} {p : ℕ → E}

theorem tight (hs : IsCompact S) (hv : ContinuousOn v S) (hw : ContinuousOn ω S)
    (hb : 0 < β) (hn : ∀ x ∈ S, 0 ≤ v x) {m : ℕ} {u : ℕ → E}
    (hu : ∀ i ≤ m, u i ∈ S) (hp : 0 < profit β ε v ω u m) :
    ∃ (n : ℕ) (p : ℕ → E), 0 < n ∧ (∀ i ≤ n, p i ∈ S) ∧ 0 < profit β ε v ω p n ∧
      (∀ q : ℕ → E, (∀ i ≤ n, q i ∈ S) → profit β ε v ω q n ≤ profit β ε v ω p n) ∧
      ∀ i < n, fee β ε v (p i) (p (i+1)) <
        |edge ω (p i) (p (i+1))| + cap β v (p i) + cap β v (p (i+1)) := by
  classical
  have hex : ∃ n : ℕ, ∃ p : ℕ → E, (∀ i ≤ n, p i ∈ S) ∧ 0 < profit β ε v ω p n :=
    ⟨m,u,hu,hp⟩
  obtain ⟨w,hw',he⟩ := Nat.find_spec hex
  obtain ⟨p,hp',hmax⟩ := maximal hs hv hw hb ε _ w hw'
  have hpos := he.trans_le (hmax w hw')
  refine ⟨_,p,profit_pos_length hpos (hn _ (hp' 0 (Nat.zero_le _))),hp',hpos,hmax,
    profit_shortest hp' hpos ?_⟩
  intro k hk q hq
  exact not_lt.mp (fun h => Nat.find_min hex hk ⟨q,hq,h⟩)

end UniqueCFT.Rigidity.Chain.Tariff
end
