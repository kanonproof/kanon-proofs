import KanonProofs.UkSavings
/-! Test cases for the app's UK savings-interest tax (`kanon-app/src/lib/options/gb-interest.test.ts`), worked out by the
definitions the theorems are about: `lake env lean scripts/UkSavingsVectors.lean`. Each case: interest and other income in
pence, the savings rates in hundredths, the interest's own tax and what it adds to the bill (other income at 20/40/45), both
in hundredths of a penny. First the edges of every band, then random ones, a third of them not whole pounds. -/
open Kanon.UkSavings

def lcg (s : Nat) : Nat := (s * 1103515245 + 12345) % 2147483648

def case (v n b h a : Nat) : String := s!"[{v},{n},{b},{h},{a},{tax 100 b h a n v},{cost 100 20 40 45 b h a n v}]"

#eval show IO Unit from do
  let mut s := 61
  let mut out : List String := []
  for (v, n) in [(1000, 49270), (1001, 49270), (500, 124640), (501, 124640), (1000, 16570), (6001, 12570), (18570, 0), (18571, 0),
      (450, 110000), (20000, 100000), (1, 100000), (2, 100000), (3, 125138), (2, 125139), (1, 125140), (125141, 0), (0, 60000)] do
    out := out ++ [case (v * 100) (n * 100) 20 40 45, case (v * 100) (n * 100) 24 44 49]
  for i in [0:400] do
    let cents := if i % 3 == 0 then 1 else 100
    s := lcg s
    let n := (s / 7 % ((if i % 3 == 0 then 220000 else 60000) * 100 / cents)) * cents
    s := lcg s
    let v := (s / 7 % ((if i % 2 == 0 then 3000 else 70000) * 100 / cents)) * cents
    let (b, h, a) := if i % 4 < 2 then (20, 40, 45) else (24, 44, 49)
    out := out ++ [case v n b h a]
  IO.println ("[" ++ ",".intercalate out ++ "]")
