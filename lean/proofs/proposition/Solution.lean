import Target

private theorem seven_prime : Nat.Prime 7 := by decide
local instance : Fact (Nat.Prime 7) := ⟨seven_prime⟩

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  have hDegree : Module.finrank (ZMod 7) (GaloisField 7 5) = 5 :=
    GaloisField.finrank 7 (by decide)
  have hCard : Nat.card (ZMod 7) = 7 := Nat.card_zmod 7
  obtain ⟨x, hOrder, _, hNorm, _⟩ :=
    h (ZMod 7) (GaloisField 7 5) 7 hCard hDegree (by decide) 0 2 (by decide)
  change orderOf x = 5602 at hOrder
  have hPow : x ^ 5602 = 1 := hOrder ▸ pow_orderOf_eq_one x
  have hNorm' := FiniteField.algebraMap_norm_eq_pow_sum (ZMod 7) (GaloisField 7 5) x
  rw [hDegree, hCard, hNorm] at hNorm'
  have hSum : ∑ i ∈ Finset.range 5, (7 : ℕ) ^ i = 2801 := by decide
  rw [hSum] at hNorm'
  have hTwo : (2 : ZMod 7) ^ 2 = 1 := by
    apply (algebraMap (ZMod 7) (GaloisField 7 5)).injective
    rw [map_pow, hNorm', ← pow_mul, map_one]
    exact hPow
  exact (by decide : (2 : ZMod 7) ^ 2 ≠ 1) hTwo
