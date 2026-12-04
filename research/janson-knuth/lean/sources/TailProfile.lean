import LongTail

namespace Shellsort.JK.Tail

def cellPrice (q : ℤ) : ℤ := if 0 ≤ q then 1500*q else 1750*q

def listPrice (q : List ℤ) : ℤ := (q.map cellPrice).sum

structure Profile where
  heights : List ℤ
  high : ℤ

def Profile.score (p : Profile) : ℤ := listPrice p.heights + (54*2048)*p.high

def Profile.passes (p : Profile) : Bool :=
  decide (p.heights.length = 512 ∧ p.high ≤ 0 ∧ 0 < p.score)

theorem Profile.of_pass {p : Profile} (hp : p.passes = true) :
    p.heights.length = 512 ∧ p.high ≤ 0 ∧ 0 < p.score := of_decide_eq_true hp

end Shellsort.JK.Tail
