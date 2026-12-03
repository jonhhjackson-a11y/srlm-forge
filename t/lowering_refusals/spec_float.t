t 1
task tf(p: float) returns (q: float)
  ensures q == sf(p)
spec fun sf(a: float): float = a
{
  q := p;
}
