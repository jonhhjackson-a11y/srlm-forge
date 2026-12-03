datatype Pt = Pt(x: int, y: int)
t 1
task tf(p: Pt, n: int) returns (q: Pt)
  ensures q == p
{
  q := p;
  var i: int := 0;
  while i < n
    invariant q == p
    decreases n - i
  {
    q := p;
    i := i + 1;
  }
}
